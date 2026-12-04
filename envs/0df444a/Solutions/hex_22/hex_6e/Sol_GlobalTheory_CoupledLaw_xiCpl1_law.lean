-- Prove2me | solution 1 for GlobalTheory.CoupledLaw.xiCpl1_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:14:18.325333+00:00
-- url     : https://prove2.me/submissions/dfeff6c3-34be-4960-b002-b9e55de640df

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Theorems.hex_81.hex_46.Thm_GlobalTheory_CoupledLaw_psiAt_source
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_CoupledLaw_psiAt_target
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_27.hex_47.Thm_GlobalTheory_Mem_Col2_PtAt_repY_mem
import Theorems.hex_14.hex_19.Thm_GlobalTheory_TopInv_repY_mem
import Theorems.hex_eb.hex_f7.Thm_GlobalTheory_TopLaw_LevAt_inv
import Theorems.hex_27.hex_12.Thm_GlobalTheory_TopLaw_coset_sub
import Theorems.hex_02.hex_99.Thm_GlobalTheory_TopLaw_repY_mem
import Theorems.hex_a1.hex_db.Thm_GlobalTheory_TopLaw_rhoT_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw
noncomputable section
open GlobalTheory GlobalTheory.CoupledLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.CoupledLaw
theorem _root_.solution {u : Pr.Word} {al : L.β m2} {b : L.β (m2 + 1)} (hX : X.Ok) (hPr : Pr.Ok) (hL : L.Ok Ch sel mu cst G m2)
    {γ : UF X.E (R.N m2)} {γ' : UF X.E (R.N (m2 + 1))} {p q : ChPt (R := R) sel mu u m2} {p' q' : ChPt (R := R) sel mu u (m2 + 1)}
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hp1 : Y ∈ ybSet sel mu cst p'.deco.1.N)
    (hp2 : (fun v => γ'.1 v) '' Y ∈ ybSet sel mu cst q'.deco.1.N)
    {κ : GLQ X.E (R.N m2) (rowSG Pr sel mu)} {κ' : GLQ X.E (R.N (m2 + 1)) (rowSG Pr sel mu)} {a a' : rowSG Pr sel mu → X.Kˣ}
    (hκ : ∀ P, frsF sel mu q P = γ.1 * (frsF sel mu p P * ((κ P)⁻¹).1))
    (hκ' : ∀ P, frsF sel mu q' P = γ'.1 * (frsF sel mu p' P * ((κ' P)⁻¹).1))
    (ha : ∀ P, LevAt (L.levG m2 al) (L.levQ m2 al) P (κ P) (a P))
    (ha' : ∀ P, LevAt (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b) P (κ' P) (a' P)) (x : HomE X.E (R.N m2) (R.N (m2 + 1)))
    (e0 : phiT X.K q.deco.1 q'.deco.1 (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = phiT X.K p.deco.1 p'.deco.1 x) :
    XiCpl1 Ch sel mu cst L m2 al q q' ((fun v => γ'.1 v) '' Y) (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) *
        ∏ P : rowSG Pr sel mu, (rhoS Ch sel mu m2 P ((LinearEquiv.det (κ⁻¹ P).1 : X.Eˣ) : X.E) *
          rhoT Ch sel mu m2 P ((LinearEquiv.det (κ'⁻¹ P).1 : X.Eˣ) : X.E)) =
      (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K) * XiCpl1 Ch sel mu cst L m2 al p p' Y x := by
  unfold XiCpl1
  rw [e0, mul_assoc, mul_left_comm _ (phiT _ _ _ _), ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Units.coe_prod, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun P _ => ?_)
  obtain ⟨v, hv, ev⟩ := TopLaw.repY_mem hp2
  have e1 : inFr (frsF sel mu q P) (frsF sel mu q' P) (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) =
      (κ' P).1.toLinearMap ∘ₗ (inFr (frsF sel mu p P) (frsF sel mu p' P) x ∘ₗ ((κ P)⁻¹).1.toLinearMap) := by
    rw [hκ, hκ']
    refine LinearMap.ext fun w => ?_
    show (κ' P).1 ((frsF sel mu p' P).symm (γ'.1.symm (γ'.1 (x (γ.1.symm (γ.1 (frsF sel mu p P (((κ P)⁻¹).1 w)))))))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  have e2 : (frsF sel mu q' P).symm (repY ((fun v => γ'.1 v) '' Y)) = (κ' P).1 ((frsF sel mu p' P).symm v) := by
    rw [hκ', ← ev]
    show (κ' P).1 ((frsF sel mu p' P).symm (γ'.1.symm (γ'.1 v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hs := coset_sub p' hp1 hv (TopLaw.repY_mem hp1) P
  have h0 := hL.psiInv al P (inFr (frsF sel mu p P) (frsF sel mu p' P) x) ((frsF sel mu p' P).symm (repY Y))
    ((frsF sel mu p' P).symm v - (frsF sel mu p' P).symm (repY Y)) fun i => by
      split_ifs with hP
      · rw [pow_zero, inv_one, one_mul]
        exact mem_stdAt.1 (hs.1 hP) i
      · exact mem_stdAt.1 (hs.2 hP) i
  rw [add_sub_cancel] at h0
  have h1 := psiAt_source hX hPr hL (ha P).inv (inFr (frsF sel mu p P) (frsF sel mu p' P) x) ((frsF sel mu p' P).symm v)
  have h2 := psiAt_target hX hPr hL (ha' P) (L.h m2 al P)
    (inFr (frsF sel mu p P) (frsF sel mu p' P) x ∘ₗ ((κ P)⁻¹).1.toLinearMap) ((frsF sel mu p' P).symm v)
  rw [e1, e2, Pi.inv_apply, Pi.inv_apply, rhoT_inv, mul_comm (rhoS _ _ _ _ _ _), ← mul_assoc, h2, mul_assoc, h1, h0, Units.val_mul,
    mul_assoc]
end GlobalTheory.CoupledLaw
