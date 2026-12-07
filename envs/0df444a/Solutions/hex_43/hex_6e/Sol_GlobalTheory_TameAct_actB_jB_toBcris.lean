-- Prove2me | solution 1 for GlobalTheory.TameAct.actB_jB_toBcris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:28.488628+00:00
-- url     : https://prove2.me/submissions/a6008c3b-7993-489d-92f6-d916f348648d

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_8a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatum
import Theorems.hex_eb.hex_9f.Thm_GlobalTheory_TameAct_galOB_iB_of_covers
import Theorems.hex_42.hex_6d.Thm_GlobalTheory_TameAct_TWact_smul
import Theorems.hex_d1.hex_3d.Thm_GlobalTheory_TameAct_actB_jB_of_mem_L
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_TameAct_toBcris_smul
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BK_PhiMod_eq_sum_phi_bas
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_BK_rot_S
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
namespace GlobalTheory.TameAct
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι}
    {T : LocLat (Gl l) ℚ_[l] K O} {I : Ident t ϖ P T} {jB : (ι → OB l O) ≃ₗ[OB l O] TW (OB l O) T}
    {Δ : Descent P} (hcmp : IsCrisCmp I jB) (hdesc : IsGalDesc (sQ l) I Δ) {g : Gl l}
    {γ : TameGal K l e a} (hc : Covers K t ϖ (sQ l g) γ) (σ σ' : P.MMl) (hσ : σ'.1 = Δ.act γ σ.1) :
    actB (sQ l) T g (jB (toBcris t ϖ P σ)) = jB (toBcris t ϖ P σ') := by
  let f : ι → ZMod a → invL l (S O K e) := fun i => coordL P _ σ i
  let f' : ι → ZMod a → invL l (S O K e) := fun i τ =>
    ⟨ringAct γ (fun τ' => (f i τ' : K⟦X⟧)) τ, (rot_S.invL).ringAct_mem γ (fun τ' => (f i τ').2) τ⟩
  let w : ι → Vec K a ι := fun i => P.phi (bas i)
  let w' : ι → Vec K a ι := fun i => Δ.act γ (w i)
  have hw : ∀ i, w i ∈ P.L := fun i => P.phi_mem_L (P.bas_mem_M i)
  have hw' : ∀ i, w' i ∈ P.L := fun i => by
    change Δ.act γ (P.phi (bas i)) ∈ P.L
    rw [Δ.act_phi]
    exact P.phi_mem_L (Δ.act_mem_M γ _ (P.bas_mem_M i))
  have hwS : ∀ i, w i ∈ P.MMl := fun i => P.ext_mono ((A_le_S l e).trans (le_away _ _)) (hw i)
  have hwS' : ∀ i, w' i ∈ P.MMl := fun i => P.ext_mono ((A_le_S l e).trans (le_away _ _)) (hw' i)
  have e1 : σ = ∑ i, (⟨(fun τ => (f i τ : K⟦X⟧)) • w i,
      P.smul_tot_mem_ext (fun τ => (f i τ).2) (hwS i)⟩ : P.MMl) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact P.eq_sum_phi_bas σ.1
  have e2 : σ' = ∑ i, (⟨(fun τ => (f' i τ : K⟦X⟧)) • w' i,
      P.smul_tot_mem_ext (fun τ => (f' i τ).2) (hwS' i)⟩ : P.MMl) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, hσ]
    conv_lhs => rw [P.eq_sum_phi_bas σ.1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Δ.act_smul_tot]
    rfl
  rw [e1, e2, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL := actB_jB_of_mem_L hcmp hdesc hc (hw i) (hw' i) rfl (hwS i) (hwS' i)
  rw [toBcris_smul P (f i) (w i) (hwS i), toBcris_smul P (f' i) (w' i) (hwS' i), jB.map_smul, jB.map_smul]
  change TWact (galOB O (sQ l g)) T g (_ • _) = _
  rw [TWact_smul]
  change _ • actB (sQ l) T g _ = _
  rw [hL, galOB_iB_of_covers t ϖ hc (f i) (f' i) (fun τ => rfl)]
end GlobalTheory.TameAct
