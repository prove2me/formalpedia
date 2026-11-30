-- Prove2me | solution 1 for GlobalTheory.ArcPull.weilQkIs_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:16.043001+00:00
-- url     : https://prove2.me/submissions/e519db6f-be74-4bb9-a841-6667b001ded0

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_71.hex_54.Thm_GlobalTheory_ArcPull_exists_isFibreIso
import Theorems.hex_14.hex_78.Thm_GlobalTheory_ArcPull_exists_famUp
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_ArcPull_exists_lineUp
import Theorems.hex_30.hex_55.Thm_GlobalTheory_ArcPull_phiRel_up
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
omit hκ
variable (hD)
namespace GlobalTheory.ArcPull
theorem _root_.solution (hF : Compat φ F) {k : ℕ} {p q : QkPt D F k} {p' q' : QkPt D' F k} (hp : p'.y = hD.xe.symm p.y)
    (hpg : IsPullGtF φ hD F p.g p'.g) (hq : q'.y = hD.xe.symm q.y) (hqg : IsPullGtF φ hD F q.g q'.g) {ζ : F}
    (H : WeilQkIs D F k p q ζ) : WeilQkIs D' F k p' q' ζ := by
  intro w' v' hw' hv' s s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄ α
  obtain ⟨κ, κ', hκ⟩ := exists_isFibreIso hD hF
  obtain ⟨w, hw, vw⟩ := exists_lineUp hD hF hpg.1 w' hw'
  obtain ⟨v, hv, vv⟩ := exists_lineUp hD hF hqg.1 v' hv'
  choose up hup using exists_famUp hκ hF (k := k)
  have e := (isSmul_iff _ _ _).1 (H w v hw hv _ _ _ _ _ (phiRel_up hκ hF hq hqg vv (hup s) (hup s₁) r₁)
    (phiRel_up hκ hF hp hpg vw (hup s₁) (hup s₂) r₂) (phiRel_up hκ hF hp hpg vw (hup s) (hup s₃) r₃)
    (phiRel_up hκ hF hq hqg vv (hup s₃) (hup s₄) r₄))
  refine sec_ext_val D'.P.isLB (s := s₂.s α) (s' := (ζ • s₄).s α) fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
  have a := hup s₂ α _ rfl _ (𝟙 _) y J J' hJ hJ'
  rw [e, sval_smul _ _ _ _ y hJ, hup s₄ α _ rfl _ (𝟙 _) y J J' hJ hJ', Category.assoc, hκ.fst, mul_left_comm] at a
  rw [sval_smul _ _ _ _ y hJ']
  exact ((Units.mul_right_inj _).1 a).symm
end GlobalTheory.ArcPull
