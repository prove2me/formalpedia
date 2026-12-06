-- Prove2me | solution 1 for GlobalTheory.FlagMod.LowRank.exists_flagModel_dvr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:26:04.46471+00:00
-- url     : https://prove2.me/submissions/f4f75e51-fcec-4d77-8efd-63b5754dfd98

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_FlagMod_LowRank_eigFrames_top
import Theorems.hex_76.hex_6d.Thm_GlobalTheory_FlagMod_LowRank_genIn_dvr
import Theorems.hex_0a.hex_fd.Thm_GlobalTheory_FlagMod_LowRank_nonempty_proj_of_mem
import Theorems.hex_5c.hex_05.Thm_GlobalTheory_FlagMod_LowRank_pm_low
import Theorems.hex_09.hex_a1.Thm_GlobalTheory_FlagMod_exists_gChart
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
theorem exists_eCh (hm : ∀ σ, Dw.mult σ ≤ 1) (hg : GenIn Y) (M : GChart Y) (x : Y.X) (hx : x ∈ M.U) :
    ∃ k : ECh Y p, x ∈ k.V := by
  classical
  have ex : ∀ σ, ∃ ix : Fin (Dw.mult σ) → Fin M.n,
      Y.X.evaluation M.U x hx (∏ i, pm p M.toMChart σ (ix i) (ix i)) ≠ 0 := fun σ => by
    by_contra h
    push Not at h
    have := congrArg (Y.X.evaluation M.U x hx) (pm_low p hm hg M.toMChart σ).2.1
    rw [map_sum, map_one, Finset.sum_eq_zero fun ix _ => h ix] at this
    exact zero_ne_one this
  choose ix hix using ex
  let d := fun σ => ∏ i, pm p M.toMChart σ (ix σ i) (ix σ i)
  let r := resG Y.X (Y.X.basicOpen_le (∏ σ, d σ))
  have hu : ∀ σ, IsUnit (r (d σ)) := fun σ =>
    isUnit_of_dvd_unit (map_dvd r (Finset.dvd_prod_of_mem d (Finset.mem_univ σ)))
      (RingedSpace.isUnit_res_basicOpen Y.X.toRingedSpace _)
  refine ⟨⟨M, Y.X.basicOpen (∏ σ, d σ), Y.X.basicOpen_le _,
    fun σ => ((pm p M.toMChart σ).submatrix id (ix σ)).map r,
    fun σ => (hu σ).unit⁻¹.val • ((pm p M.toMChart σ).submatrix (ix σ) id).map r, fun σ => ?_, fun σ => ?_⟩, ?_⟩
  · rw [Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      (pm_low p hm hg M.toMChart σ).1]
    have : Subsingleton (Fin (Dw.mult σ)) := Fin.subsingleton_iff_le_one.2 (hm σ)
    ext i j
    obtain rfl := Subsingleton.elim i j
    have hd : d σ = pm p M.toMChart σ (ix σ i) (ix σ i) := Fintype.prod_subsingleton _ i
    rw [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, ← hd]
    exact (hu σ).val_inv_mul
  · rw [Matrix.mul_smul, ← Matrix.map_mul, ← (pm_low p hm hg M.toMChart σ).2.2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [← _root_.mul_assoc, (hu σ).val_inv_mul, _root_.one_mul]
  · refine (Y.X.evaluation_ne_zero_iff_mem_basicOpen x hx _).1 ?_
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun σ _ => hix σ
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
theorem exists_flagModel [IsNoetherianRing O] (p : Proj β) (hp : Dw.p ≤ 1) (hq : Dw.q ≤ 1) (hg : GenIn Y)
    (hP : PushInvertible Y.t.G Y.t.PP.L) : ∃ X : FlagModel Y, X.YY = Y.X := by
  have hm : ∀ σ, Dw.mult σ ≤ 1 := fun σ => by unfold Datum.mult; split_ifs <;> assumption
  have hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V := fun x =>
    (exists_gChart hP x).elim fun M hM => exists_eCh p hm hg M x hM
  exact ⟨ofFrames hm _ (eigFrames_top hm hc), rfl⟩
end Frames
end GlobalTheory.FlagMod.LowRank
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O c.F]
    [IsFractionRing O c.F] (Y : Model Xo c (algebraMap O c.F)) (p : Proj (RingHom.id c.F))
    (hint : ∀ σ k, p.κ σ k ∈ (algebraMap O c.F).range) (hp : Dw.p ≤ 1) (hq : Dw.q ≤ 1)
    (hP : PushInvertible Y.t.G Y.t.PP.L) : ∃ X : FlagModel Y, X.YY = Y.X := by
  exact (nonempty_proj_of_mem p hint).elim fun p => exists_flagModel p hp hq (genIn_dvr Y) hP
