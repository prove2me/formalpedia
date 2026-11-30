-- Prove2me | Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:18:44.633408+00:00
-- url     : https://prove2.me/theorems/1b04500a-dc04-47c9-b371-d39a6bdd5bd8
-- title:
--   Exists Dehomogenisation Twisted Chart
-- statement:
--   Definitions and structural lemmas for Exists Dehomogenisation Twisted Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsDehomogenisationTwistedChart.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToChartsStatement
import Theorems.hex_5b.hex_1c.Thm_GlobalTheory_AbLaw_SecOn_mulSec_eq_smul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory.AbLaw.Dehom
open SecOn
variable {Y : Scheme.{0}} {M H : LB Y} {V : Y.Opens}
def secUnit (σ : LB.Sec H) (k : H.ι) {O : Y.Opens} (hk : O ≤ H.U k) (h : O ≤ nonzeroLocus σ) :
    Γ(Y, O)ˣ := (isUnit_rs_of_le_nonzeroLocus σ k hk h).unit
theorem val_secUnit (σ : LB.Sec H) (k : H.ι) {O : Y.Opens} (hk : O ≤ H.U k)
    (h : O ≤ nonzeroLocus σ) : (secUnit σ k hk h).val = rs Y hk (σ.f k) := rfl
theorem rs_secUnit_zpow (σ : LB.Sec H) (k : H.ι) {O O' : Y.Opens} (hk : O ≤ H.U k)
    (h : O ≤ nonzeroLocus σ) (e : O' ≤ O) (t : ℤ) :
    rs Y e (secUnit σ k hk h ^ t).val = (secUnit σ k (e.trans hk) (e.trans h) ^ t).val := by
  have : secUnit σ k (e.trans hk) (e.trans h) =
      Units.map (rs Y e).toMonoidHom (secUnit σ k hk h) :=
    Units.ext (rs_rs _ _ _).symm
  rw [this, ← map_zpow]
  rfl
theorem secUnit_compat (σ : LB.Sec H) (k l : H.ι) {O : Y.Opens} (hH : O ≤ H.U k ⊓ H.U l)
    (h : O ≤ nonzeroLocus σ) :
    secUnit σ k (hH.trans inf_le_left) h =
      res hH (H.g k l) * secUnit σ l (hH.trans inf_le_right) h :=
  Units.ext (GlobalTheory.LB.sec_rel σ k l _ (hH.trans inf_le_right) hH)
variable (M) in

def divPow (σ : LB.Sec H) (h : V ≤ nonzeroLocus σ) (t : ℤ) :
    SecOn (tw M H t) V →ₗ[Γ(Y, V)] SecOn (tw M H 0) V where
  toFun x := twMk 0
    (fun p k => (secUnit σ k (inf_le_right.trans inf_le_right) (inf_le_left.trans h) ^ (-t)).val *
      twCoord x p k)
    fun p q k l O hp hq hM hH => by
      rw [map_mul, map_mul, rs_secUnit_zpow, rs_secUnit_zpow, twCoord_compat x p q k l hp hq hM hH,
        secUnit_compat σ k l hH, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul,
        ← Units.val_mul]
      congr 2
      rw [mul_zpow, zpow_zero, _root_.mul_one, zpow_neg (res hH (H.g k l)), mul_mul_mul_comm,
        mul_comm _ (res hM (M.g p q)), mul_mul_mul_comm, inv_mul_cancel, _root_.mul_one]
  map_add' x y := tw_ext fun p k => by simp only [twCoord_twMk, twCoord_add, mul_add]
  map_smul' a x := tw_ext fun p k => mul_left_comm _ _ _
theorem twCoord_divPow (σ : LB.Sec H) (h : V ≤ nonzeroLocus σ) (t : ℤ) (x : SecOn (tw M H t) V)
    (p : M.ι) (k : H.ι) : twCoord (divPow M σ h t x) p k =
      (secUnit σ k (inf_le_right.trans inf_le_right) (inf_le_left.trans h) ^ (-t)).val *
        twCoord x p k := rfl
theorem divPow_mulSec (σ : LB.Sec H) (h : V ≤ nonzeroLocus σ) (t : ℤ) (x : SecOn (tw M H t) V) :
    divPow M σ h (t + 1) (mulSec M t σ V x) = divPow M σ h t x :=
  tw_ext fun p k => by
    rw [twCoord_divPow, twCoord_divPow, twCoord_mulSec, ← _root_.mul_assoc,
      ← val_secUnit σ k _ (inf_le_left.trans h), ← Units.val_mul, ← zpow_add_one]
    congr 3
    ring
variable {R : Type} [CommRing R] (f : Y ⟶ Spec (CommRingCat.of R)) {ι : Type} (s : ι → LB.Sec H)
  (hx : OperatorsCommute (ι := ι) (A := fun t => SecOnR f (tw M H t) V)
    fun i t => SecOnR.mulSec f M t (s i) V)
  (i : ι) (h : V ≤ nonzeroLocus (s i)) (r : ι → Γ(Y, V))
  (hr : ∀ j k, rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s j).f k) =
    rs Y (inf_le_left : V ⊓ H.U k ≤ V) (r j) * rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s i).f k))
def dehom : GrSum hx →ₛₗ[MvPolynomial.eval₂Hom (cst f V) r] SecOnR f (tw M H 0) V where
  toFun := GrSum.desc hx fun t => SecOnR.lin f (divPow M (s i) h t)
  map_add' := map_add _
  map_smul' p m := by
    have hX (j : ι) (m : GrSum hx) :
        GrSum.desc hx (fun t => SecOnR.lin f (divPow M (s i) h t))
          ((MvPolynomial.X j : MvPolynomial ι R) • m) =
        r j • GrSum.desc hx (fun t => SecOnR.lin f (divPow M (s i) h t)) m := by
      induction m using DirectSum.Decomposition.inductionOn (GrSum.grading hx) with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | @homogeneous n a =>
        obtain ⟨_, a, rfl⟩ := a
        rw [GrSum.X_smul_of, GrSum.desc_of, GrSum.desc_of]
        have e (b : SecOn (tw M H n) V) :
            divPow M (s i) h (n + 1) (mulSec M n (s j) V b) = r j • divPow M (s i) h n b := by
          rw [mulSec_eq_smul (s i) (s j) (r j) (hr j), map_smul, divPow_mulSec]
        exact e a
    induction p using MvPolynomial.induction_on generalizing m with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul, map_smul]
      rfl
    | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
    | mul_X p j hp => rw [mul_smul, hp, hX, map_mul, MvPolynomial.eval₂Hom_X', mul_smul]
end GlobalTheory.AbLaw.Dehom
namespace GlobalTheory.AbLaw
open Dehom
end GlobalTheory.AbLaw


