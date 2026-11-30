-- Prove2me | Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:29:44.674207+00:00
-- url     : https://prove2.me/theorems/828b03c6-ddd4-483a-b5f3-4b9a4be432f5
-- title:
--   Subst ZOf XCoord ZA
-- statement:
--   Definitions and structural lemmas for Subst ZOf XCoord ZA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
namespace Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem rank_eq (j : ℕ) : (X.Fl.Pj j).m + 1 = NN X.G.P.m X.Fl.t j := by
  cases j with
  | zero => simp [Fills.Pj, NN]
  | succ j => simp only [Fills.Pj, Places.withWt, NN]; omega
structure Frm (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) where
  g : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)
  g' : ∀ v : X.Pl, GL (Fin ((X.Pj (j + 1)).m + 1)) (X.G.P.Qq v)
  hg : ∀ v, X.latAt v j La.2 = colSpan (X.G.P.W v) (g v : Matrix _ _ (X.G.P.Qq v))
  hg' : ∀ v, X.latAt v (j + 1) La'.2 = colSpan (X.G.P.W v) (g' v : Matrix _ _ (X.G.P.Qq v))
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
def tw (v : X.Pl) (s : Fin (X.G.P.n' v)) : X.G.P.Qq v →+* Kc :=
  (algebraMap X.G.Kf Kc).comp ((X.G.P.ι v).comp (X.G.P.σ v ^ s.val : X.G.P.Qq v ≃+* X.G.P.Qq v).toRingHom)
def mAt (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v))
    (A : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) Kc :=
  (A.map (tw X Kc v s)).submatrix (finCongr (rank_eq X j).symm) (finCongr (rank_eq X j).symm)
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
def Pf (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) Kc :=
  if IsOddPos s then mAt X Kc j v s ((φ.g v)⁻¹ : GL _ _) else (mAt X Kc j v s (φ.g v))ᵀ
def Pi (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) Kc :=
  if IsOddPos s then mAt X Kc j v s (φ.g v) else (mAt X Kc j v s ((φ.g v)⁻¹ : GL _ _))ᵀ
def Qf (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc :=
  if IsOddPos s then (mAt X Kc (j + 1) v s (φ.g' v))ᵀ else mAt X Kc (j + 1) v s ((φ.g' v)⁻¹ : GL _ _)
def Qi (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc :=
  if IsOddPos s then (mAt X Kc (j + 1) v s ((φ.g' v)⁻¹ : GL _ _))ᵀ else mAt X Kc (j + 1) v s (φ.g' v)
def linF : X.ZA j → MvPowerSeries (X.ZA j) Kc
  | ⟨v, (s, ab)⟩ => ∑ ab' : Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t (j + 1)),
      MvPowerSeries.C ((Pf Kc φ v s ⊗ₖ Qf Kc φ v s) ab ab') * MvPowerSeries.X ⟨v, (s, ab')⟩
def linI : X.ZA j → MvPowerSeries (X.ZA j) Kc
  | ⟨v, (s, ab)⟩ => ∑ ab' : Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t (j + 1)),
      MvPowerSeries.C ((Pi Kc φ v s ⊗ₖ Qi Kc φ v s) ab ab') * MvPowerSeries.X ⟨v, (s, ab')⟩
def bc (z z' : X.ZA j) : Kc := MvPowerSeries.coeff (Finsupp.single z' 1) (linF Kc φ z)
variable (X) in

def zOfX (j : ℕ) : X.ZA j → MvPowerSeries (X.EA j ⊕ X.EA j) Kc
  | ⟨v, (s, a, b)⟩ =>
    if IsOddPos s then ∑ r : Fin (X.G.P.n' v / 2),
      MvPowerSeries.C (algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] ((X.om v).omS r)))) *
        MvPowerSeries.X (Sum.inr ⟨v, (r, a, b)⟩)
    else ∑ r : Fin (X.G.P.n' v / 2),
      MvPowerSeries.C (algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] ((X.om v).om r)))) *
        MvPowerSeries.X (Sum.inl ⟨v, (r, a, b)⟩)
def invF : X.ZA j → MvPowerSeries (X.EA j ⊕ X.EA j) Kc
  | ⟨v, (s, ab)⟩ => ∑ ab' : Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t (j + 1)),
      MvPowerSeries.C ((Pi Kc φ v s ⊗ₖ Qi Kc φ v s) ab ab') * zOfX X Kc j ⟨v, (s, ab')⟩
def thA (F : MvPowerSeries (X.ZA j) Kc) : MvPowerSeries (X.EA j ⊕ X.EA j) Kc :=
  MvPowerSeries.subst (invF Kc φ) F
section Lin
variable {K : Type*} [Field K]
end Lin
section Dual
variable {n' : ℕ} (B : OmBasis p n')
end Dual
section Main
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')
end Main
section Ex
variable (X : Sys p)
end Ex
section Uniq
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')
end Uniq
end Formalism.L2.G.Pend


