-- Prove2me | Definitions.hex_ad.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDZHeckeGen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDZHeckeGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:00:07.654308+00:00
-- url     : https://prove2.me/theorems/add99197-8c17-494b-b459-e312d683c0fe
-- title:
--   Is DZHecke Gen
-- statement:
--   Definitions and structural lemmas for Is DZHecke Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDZHeckeGen.lean

import Mathlib
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfCompRangeRestrict
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KTypeTest GlobalTheory.KTypeDatum GlobalTheory.DZero
namespace GlobalTheory.DZeroHecke
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def IsDZType (π₀ : IrrGL k) {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀]
    (σ : Representation ℂ (GL (Fin π₀.1) 𝓀[k]) W₀) : Prop :=
  FiniteDimensional ℂ W₀ ∧ σ.IsIrreducible ∧ FinCusp σ ∧ ∃ j : W₀ →ₗ[ℂ] π₀.2.rep.V, HasType π₀.rep σ j
variable {d t N : ℕ}
abbrev dzBlocks (hN : ∑ _i : Fin t, d = N) : (Σ _a : Fin t, Fin d) ≃ Fin N :=
  stdBlocks (fun _ : Fin t => d) hN
variable (k) in

def dzJ (hN : ∑ _i : Fin t, d = N) : Subgroup (KO k (Fin N)) :=
  (parahoric k (dzBlocks hN)).subgroupOf (KO k (Fin N))
variable (k) in

def dzJIncl (hN : ∑ _i : Fin t, d = N) : dzJ k hN →* parahoric k (dzBlocks hN) :=
  (((KO k (Fin N)).subtype).comp (dzJ k hN).subtype).codRestrict _ fun x => x.2
def dzTau {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀] (σ : Representation ℂ (GL (Fin d) 𝓀[k]) W₀)
    (hN : ∑ _i : Fin t, d = N) : Representation ℂ (dzJ k hN) (PiTensorProduct ℂ fun _a : Fin t => W₀) :=
  (piTensor fun _a : Fin t => σ).comp ((parahoricProj k (dzBlocks hN)).comp (dzJIncl k hN))
def dzPerm (hN : ∑ _i : Fin t, d = N) (i : ℕ) : Equiv.Perm (Fin N) :=
  if h : i + 1 < t then
    ((dzBlocks hN).symm.trans (Equiv.sigmaCongrLeft (β := fun _ : Fin t => Fin d) (Equiv.swap (⟨i, by omega⟩ : Fin t) ⟨i + 1, h⟩))).trans (dzBlocks hN)
  else 1
variable (k) in

def dzW (hN : ∑ _i : Fin t, d = N) (i : ℕ) : KO k (Fin N) :=
  toKO k (Fin N) ((Matrix.permMatrixHom (R := 𝒪[k])).toHomUnits (dzPerm hN i))
variable (k) in

def dzCoset (hN : ∑ _i : Fin t, d = N) (i : ℕ) : Set (KO k (Fin N)) :=
  {g | ∃ a b : dzJ k hN, g = (a : KO k (Fin N)) * dzW k hN i * b}
def IsDZHeckeGen {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀] (σ : Representation ℂ (GL (Fin d) 𝓀[k]) W₀)
    (hN : ∑ _i : Fin t, d = N) (q : ℕ) (i : ℕ) (T : Module.End ℂ (indSpace (dzJ k hN) (dzTau σ hN))) : Prop :=
  (∀ κ : KO k (Fin N), T * ind (dzJ k hN) (dzTau σ hN) κ = ind (dzJ k hN) (dzTau σ hN) κ * T) ∧
    (T - (q : ℂ) • 1) * (T + 1) = 0 ∧
    ∀ f : indSpace (dzJ k hN) (dzTau σ hN), (∀ g ∈ dzCoset k hN i, f.1 g = 0) → (T f).1 1 = 0
variable (k) in

def dzQ (d : ℕ) : ℕ := resCard k ^ d
def dzT {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀] (σ : Representation ℂ (GL (Fin d) 𝓀[k]) W₀)
    (hN : ∑ _i : Fin t, d = N) (i : ℕ) : Module.End ℂ (indSpace (dzJ k hN) (dzTau σ hN)) :=
  Classical.epsilon (IsDZHeckeGen σ hN (dzQ k d) i)
end GlobalTheory.DZeroHecke


