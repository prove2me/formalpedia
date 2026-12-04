-- Prove2me | Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:47:55.81317+00:00
-- url     : https://prove2.me/theorems/81f0fe93-5bb2-537d-96dc-1943c1185fa9
-- title:
--   Exists Family Iff Rational Hecke
-- statement:
--   Definitions and structural lemmas for Exists Family Iff Rational Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFamilyIffRationalHecke.lean

import Mathlib
import Definitions.hex_af.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalHeckeScalars
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace GlobalTheory.HeckeTieCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.FWT
  Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Local
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
def IndexPlace (P : PlE D.host) : Prop :=
  IsSplitPl D.host P ∧ Bridge.SplitOff P (R.Sb : Set (Pl D.host.E)) ∧ (∃ i', P ∉ D.ntw.S0 i') ∧
    ((2 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal
variable {WL : ℕ → Type} [∀ j, AddCommGroup (WL j)] [∀ j, Module D.what₂.LL (WL j)]
  (e : ∀ i : Fin D.R.m, WL ((i : ℕ) + 1) ≃ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL))
def FamilyTie (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (WL j)) : Prop :=
  ∀ (i : Fin D.R.m) (k : ℕ) (P : PlE D.host), IsSplitPl D.host P → Bridge.SplitOff P (R.Sb : Set (Pl D.host.E)) →
    (∃ i', P ∉ D.ntw.S0 i') → ((2 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → k ≤ D.R.r →
    ∀ (α : GA D (Wc D i)) (Rc : Finset (GA D (Wc D i))), IsHeckeAt (Wc D i) P k α →
      Bridge.IsDC (levG (Wc D i) (R.βW i) (R.datWp i R.triv)) α Rc →
      ∀ x : WL ((i : ℕ) + 1), (LinearMap.id : WL ((i : ℕ) + 1) →ₗ[D.what₂.LL] WL ((i : ℕ) + 1)) x = x →
        (R.HW i (sg0 D A)).e ((R.FW i).j (sg0 D A) (e i (hL ((i : ℕ) + 1) k P x))) =
          (((((R.C.mu0 i).val P : ℂˣ) : ℂ))⁻¹ ^ k * (((Nat.card (kP P) : ℕ) : ℂ) ^ (k * (D.R.nV / 2)))⁻¹) •
            heckeOn (R.MW i (sg0 D A)) Rc ((R.HW i (sg0 D A)).e ((R.FW i).j (sg0 D A) (e i x)))
def FamilyKeeps (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (WL j)) : Prop :=
  ∀ (i : Fin D.R.m) (k : ℕ) (P : PlE D.host), IndexPlace R P → k ≤ D.R.r →
    ∀ x : WL ((i : ℕ) + 1), e i x ∈ (R.FW i).WK → e i (hL ((i : ℕ) + 1) k P x) ∈ (R.FW i).WK
end Local
section Comparison₂
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  {WL : ℕ → Type} [∀ j, AddCommGroup (WL j)] [∀ j, Module D.what₂.LL (WL j)]
  (e : ∀ i : Fin D.R.m, WL ((i : ℕ) + 1) ≃ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL))
end Comparison₂
end GlobalTheory.HeckeTieCompare


