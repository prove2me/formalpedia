-- Prove2me | Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
-- name    : Tile_TwoHAM_Basic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:37:11.849809+00:00
-- url     : https://prove2.me/theorems/e8a0f91f-b18f-4c9c-bbe6-8b31d24f7c26
-- title:
--   Tile.TwoHAM.Basic
-- statement:
--   Two-handed (2HAM) assembly at temperature one: the frozen definitions.
--
--   Definition layer of module `Tile.TwoHAM.Basic` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/TwoHAM/Basic.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Mathlib.Tactic

namespace Tile

namespace TwoHAM

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

structure System (d : ℕ) (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))

namespace System

variable (H : System d Label)

def IsLegalAssembly (α : RawAssembly d (GluePort Label)) : Prop :=
  UsesOnly H.tileSet α ∧ IsAssembly α ∧
    Stable 1 H.glue.interactionLaw α

abbrev Assembly :=
  {α : RawAssembly d (GluePort Label) // H.IsLegalAssembly α}

end System

@[simp] theorem configuration_translate_zero {α : Type*}
    (c : Configuration (Position d) α) : c.translate 0 = c := by
  funext p
  change c (p - 0) = c p
  rw [sub_zero]

theorem configuration_translate_neg {α : Type*}
    (v : Position d) (c : Configuration (Position d) α) :
    (c.translate v).translate (-v) = c := by
  funext p
  change c ((p - (-v)) - v) = c p
  congr 1
  ext i
  simp

theorem configuration_translate_translate {α : Type*}
    (v w : Position d) (c : Configuration (Position d) α) :
    (c.translate v).translate w = c.translate (w + v) := by
  funext p
  change c ((p - w) - v) = c (p - (w + v))
  congr 1
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

namespace System

variable (H : System d Label)

def TranslationEquivalent (α β : H.Assembly) : Prop :=
  ∃ v : Position d, β.1 = α.1.translate v

theorem translationEquivalent_equivalence :
    Equivalence H.TranslationEquivalent where
  refl α := ⟨0, (configuration_translate_zero α.1).symm⟩
  symm := by
    rintro α β ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    calc
      α.1 = (α.1.translate v).translate (-v) :=
        (configuration_translate_neg v α.1).symm
      _ = β.1.translate (-v) := by rw [← hv]
  trans := by
    rintro α β γ ⟨v, hv⟩ ⟨w, hw⟩
    refine ⟨w + v, ?_⟩
    calc
      γ.1 = β.1.translate w := hw
      _ = (α.1.translate v).translate w := by rw [hv]
      _ = α.1.translate (w + v) :=
        configuration_translate_translate v w α.1

def translationSetoid : Setoid H.Assembly where
  r := H.TranslationEquivalent
  iseqv := H.translationEquivalent_equivalence

abbrev Supertile := Quotient H.translationSetoid

def classOf (α : H.Assembly) : H.Supertile :=
  Quotient.mk H.translationSetoid α

def Nonoverlap (α β : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p, α p = none ∨ β p = none

def overlay (α β : RawAssembly d (GluePort Label)) :
    RawAssembly d (GluePort Label) := fun p =>
  match α p with
  | some t => some t
  | none => β p

def StableCombination (α β γ : H.Assembly) : Prop :=
  ∃ v : Position d,
    Nonoverlap α.1 (β.1.translate v) ∧
      γ.1 = overlay α.1 (β.1.translate v)

def Combines (A B C : H.Supertile) : Prop :=
  ∃ α β γ : H.Assembly,
    H.classOf α = A ∧ H.classOf β = B ∧
      H.classOf γ = C ∧ H.StableCombination α β γ

def singletonAssembly (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) : H.Assembly := by
  refine ⟨ATAM.System.SingletonRoot.raw p t, ?_⟩
  refine ⟨?_, ATAM.System.SingletonRoot.raw_isAssembly p t, ?_⟩
  · intro q candidate hq
    by_cases hqp : q = p
    · subst q
      rw [ATAM.System.SingletonRoot.raw_root] at hq
      exact Option.some.inj hq ▸ ht
    · rw [ATAM.System.SingletonRoot.raw_of_ne t hqp] at hq
      contradiction
  · exact stable_one_of_bindingConnected
      (ATAM.System.SingletonRoot.raw_bindingConnected
        H.glue.interactionLaw p t)

def Initial (A : H.Supertile) : Prop :=
  ∃ p : Position d, ∃ t : TileType d (GluePort Label),
    ∃ ht : t ∈ H.tileSet,
      H.classOf (H.singletonAssembly p t ht) = A

inductive FinitelyProducible : H.Supertile → Prop
  | initial {A} : H.Initial A → FinitelyProducible A
  | combine {A B C} :
      FinitelyProducible A →
      FinitelyProducible B →
      H.Combines A B C →
      FinitelyProducible C

abbrev Producible (A : H.Supertile) : Prop :=
  H.FinitelyProducible A

def translateWord (v : Position d)
    (w : TypedWord d (GluePort Label)) :
    TypedWord d (GluePort Label) := w.translate v

def ContainsWord (A : H.Supertile)
    (w : TypedWord d (GluePort Label)) : Prop :=
  ∃ α : H.Assembly, H.classOf α = A ∧
    ∃ v : Position d,
      ∀ z ∈ w,
        α.1 (Position.translate v z.1) = some z.2

def PathProducible
    (P : TypedPath d H.glue.interactionLaw) : Prop :=
  ∃ A : H.Supertile, H.Producible A ∧ H.ContainsWord A P.nodes

def PrefixRayProducible
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∀ n, H.PathProducible (R.prefixPath n)

def PrefixPumpsAt
    (P : TypedPath d H.glue.interactionLaw) (i j : ℕ)
    (hij : i < j) (hj : j < P.nodes.length) : Prop :=
  ∃ R : TypedRay d H.glue.interactionLaw,
    R.node = P.pumpWord i j hij hj ∧
      H.PrefixRayProducible R

def PrefixPumpable
    (P : TypedPath d H.glue.interactionLaw) : Prop :=
  ∃ i j, ∃ (hij : i < j) (hj : j < P.nodes.length),
    H.PrefixPumpsAt P i j hij hj

def AnchoredConflict (A : H.Supertile)
    (P : TypedPath d H.glue.interactionLaw) : Prop :=
  ∃ α : H.Assembly, H.classOf α = A ∧
    ∃ v : Position d,
      α.1 (Position.translate v P.head.1) = some P.head.2 ∧
        Conflict α.1 (translateWord v P.nodes)

def Fragile2HAM
    (P : TypedPath d H.glue.interactionLaw) : Prop :=
  ∃ A : H.Supertile, H.Producible A ∧ H.AnchoredConflict A P

def RayPrefixPumpable
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∃ j, H.PrefixPumpable (R.prefixPath j)

def RayAnchoredConflict (A : H.Supertile)
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∃ α : H.Assembly, H.classOf α = A ∧
    ∃ v : Position d,
      α.1 (Position.translate v (R.node 0).1) =
        some (R.node 0).2 ∧
      ∃ n, ∃ t : TileType d (GluePort Label),
        α.1 (Position.translate v (R.node n).1) = some t ∧
          t ≠ (R.node n).2

def RayFragile2HAM
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∃ A : H.Supertile,
    H.Producible A ∧ H.RayAnchoredConflict A R

def SubRaw (a b : RawAssembly d (GluePort Label)) : Prop :=
  ∀ x t, a x = some t → b x = some t

def OmegaLimit (α : H.Assembly) : Prop :=
  ∃ f : ℕ → H.Assembly,
    (∀ n, H.Producible (H.classOf (f n))) ∧
    (∀ n, SubRaw (f n).1 (f (n+1)).1) ∧
    (∀ x t, α.1 x = some t ↔ ∃ n, (f n).1 x = some t)

def OmegaRayProducible
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∃ α : H.Assembly, H.OmegaLimit α ∧
    ∃ v : Position d,
      ∀ x t, α.1 x = some t ↔
        ∃ n, R.node n = (x - v, t)

def OmegaPumpable
    (P : TypedPath d H.glue.interactionLaw) : Prop :=
  ∃ i j, ∃ (hij : i < j) (hj : j < P.nodes.length),
    ∃ R : TypedRay d H.glue.interactionLaw,
      R.node = P.pumpWord i j hij hj ∧
        H.OmegaRayProducible R

def RayOmegaPumpable
    (R : TypedRay d H.glue.interactionLaw) : Prop :=
  ∃ j, H.OmegaPumpable (R.prefixPath j)

end System

end TwoHAM

end Tile


