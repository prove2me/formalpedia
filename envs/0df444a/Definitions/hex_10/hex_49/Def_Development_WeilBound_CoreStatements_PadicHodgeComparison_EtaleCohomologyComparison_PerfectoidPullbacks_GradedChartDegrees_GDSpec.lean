-- Prove2me | Definitions.hex_10.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_GDSpec
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_GDSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:29:38.004857+00:00
-- url     : https://prove2.me/theorems/1049cf52-6654-47cb-871a-c401fc56a255
-- title:
--   GDSpec
-- statement:
--   Definitions and structural lemmas for GDSpec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/GradedChartDegrees/GDSpec.lean

import Mathlib
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Theorems.hex_e4.hex_34.Thm_CrystallineSemistableComparison_RL_pd_quot
import Theorems.hex_f1.hex_c9.Thm_CrystallineSemistableComparison_exists_pd_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Diso
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
structure OL : Prop where
  tf : R.TF O
  unit : ∀ u : ℕ, ¬ l ∣ u → IsUnit (u : O)
variable {l O}
abbrev Om (l : ℕ) (O : Type) [CommRing O] (m : ℕ) : Type := O ⧸ Ideal.span {(l : O) ^ m}
abbrev Iom (l : ℕ) (O : Type) [CommRing O] (m : ℕ) : Ideal (Om l O m) := (Ideal.span {(l : O)}).map (Ideal.Quotient.mk _)
def pdm (h : OL l O) (m : ℕ) : DividedPowers (Iom l O m) := (exists_pd_l l h.unit h.tf m).choose
abbrev κm (l : ℕ) (O : Type) [CommRing O] (m : ℕ) : O →+* Om l O m ⧸ Iom l O m :=
  (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)
abbrev Lm (h : OL l O) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (m : ℕ) : (nlBase (Om l O m) (Iom l O m) (pdm h m) l).Fun :=
  nlFun (pdm h m) l X q (κm l O m)
variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
abbrev lm (T : Thick (smFun X q)) (m : ℕ) : Ideal T.B := Ideal.span {(l : T.B) ^ m}
abbrev GI (T : Thick (smFun X q)) : Ideal T.B := T.J ⊔ Ideal.span {(l : T.B)}
abbrev GB (T : Thick (smFun X q)) (m : ℕ) : Type := T.B ⧸ lm (l := l) T m
abbrev GJ (T : Thick (smFun X q)) (m : ℕ) : Ideal (GB (l := l) T m) := (GI (l := l) T).map (Ideal.Quotient.mk _)
theorem lm_le (T : Thick (smFun X q)) (m : ℕ) : Ideal.span {(l : O) ^ m} ≤ (lm (l := l) T m).comap T.i := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change T.i ((l : O) ^ m) ∈ lm (l := l) T m
  rw [map_pow, map_natCast]
  exact Ideal.mem_span_singleton_self _
def iG (T : Thick (smFun X q)) (m : ℕ) : Om l O m →+* GB (l := l) T m := Ideal.quotientMap _ T.i (lm_le T m)
def thG (T : Thick (smFun X q)) (m : ℕ) : T.B ⧸ T.J →+* GB (l := l) T m ⧸ GJ (l := l) T m :=
  Ideal.quotientMap _ (Ideal.Quotient.mk _) fun _ hx => Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hx)
def Good (T : Thick (smFun X q)) (m : ℕ) : Prop :=
  R.TF T.B ∧ R.PdI (GI (l := l) T) ∧
    ∀ x ∈ GI (l := l) T, x ∈ lm (l := l) T m → ∀ j : ℕ, j ≠ 0 → ∀ y : T.B, (j.factorial : T.B) * y = x ^ j → y ∈ lm (l := l) T m
def GD (T : Thick (smFun X q)) (m : ℕ) (hT : Good (l := l) T m) : DividedPowers (GJ (l := l) T m) :=
  (RL.pd_quot hT.1 (GI (l := l) T) (lm (l := l) T m) hT.2.1 hT.2.2).choose
end CrystallineSemistableComparison.Pb.Diso


