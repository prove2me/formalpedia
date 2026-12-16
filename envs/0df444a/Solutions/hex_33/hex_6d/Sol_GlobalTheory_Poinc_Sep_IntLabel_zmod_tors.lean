-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.IntLabel.zmod_tors
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:29:47.192136+00:00
-- url     : https://prove2.me/submissions/55af75d0-304e-4327-9b8d-a229089ad6bd

import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveLabelHomLatticeModLevelThetaMemberStatement
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelClassZeroOfDividesAllThetaConstantsStatement
import Definitions.hex_fe.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateLabelThetaConstantDividesAStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividingThetaConstantsGenerateIntegralTorsionLab
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.IntLabel
variable {G X : Type} [AddCommGroup G] [AddCommGroup X] {N : ℕ} {Y : G → (Fin 8 → X) → Prop}
theorem _root_.solution {p J M : ℕ} (hp : 0 < p) (hJ : 1 ≤ J) (hM : M = p ^ J) (x : ZMod M) (hx : p • x = 0) :
    ∃ y : ZMod M, x = p ^ (J - 1) • y := by
  subst hM
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have : NeZero (p ^ (J' + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  simp only [Nat.add_sub_cancel]
  have h1 : p ^ (J' + 1) ∣ p * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    simpa [nsmul_eq_mul] using hx
  have h2 : p ^ J' ∣ x.val := by
    exact Nat.dvd_of_mul_dvd_mul_left hp (dvd_trans (by rw [pow_succ']) h1)
  obtain ⟨m, hm⟩ := h2
  refine ⟨(m : ZMod (p ^ (J' + 1))), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]
