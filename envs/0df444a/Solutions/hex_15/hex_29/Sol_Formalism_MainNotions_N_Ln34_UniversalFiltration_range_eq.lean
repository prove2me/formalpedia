-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:16.444026+00:00
-- url     : https://prove2.me/submissions/4817223c-2319-419b-86a6-43d43df11125

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_54.hex_9b.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_pt_root
import Theorems.hex_a0.hex_e9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_phi_zero
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_ae.hex_41.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_levQ_pt
import Theorems.hex_13.hex_04.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_valAt_mem
import Theorems.hex_15.hex_08.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_span_le_range
import Theorems.hex_2e.hex_52.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_Phi_apply
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : adm1 D HW F Cm) (hdR : DdRFull D) (hDi : DiRank D HW F Cm) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2)
    (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ζ : ↥LL.1)
    (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ)
    (r : ℕ) (bL : Basis (Fin r) ↥(OL LL) (LcQ ((HW l).W K 1 LL hG) T π' c)) (rep : Fin r → ((HW l).W K 1 LL hG).DD T)
    (hrep : ∀ k, rep k ∈ NcS ((HW l).W K 1 LL hG) T (c - 1)) (hbrep : ∀ k, bL k = mkL ((HW l).W K 1 LL hG) T π' c (rep k) (hrep k))
:
    LinearMap.range (UniversalLiftFrames.Phi ((HW l).W K 1 LL hG) T c ζ rep) = (Formalism.MainNotions.DeltaInvariantLattices.ιDi ((HW l).W K 1 LL hG) T c) := by
  classical
  have hs : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hp4 : Formalism.MainNotions.DeltaInvariantLattices.p4 ((HW l).W K 1 LL hG) (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) T := (hA l K 1 LL hG).2.2.2.1 T hT
  have hζ := pt_root D HW K LL hG c τ ζ hpt
  obtain ⟨hc0, hc1⟩ := ModelFPf.levQ_pt ((HW l).W K 1 LL hG) hs c ζ hζ.1 hζ.2
  have hφπ := phi_zero D HW hl K LL hG π' E hp9 c ζ hζ
  obtain ⟨-, ⟨-, -, -, ⟨r0, b, hbΔ, hbu, -⟩, -⟩, -⟩ :=
    (hA l K 1 LL hG).2.2.2.2.2.2.2.2.1 T hT hs (by rw [hp]; exact hl)
  have hrN : ∀ k, rep k ∈ ((HW l).W K 1 LL hG).N T := fun k => ((mem_NcS ((HW l).W K 1 LL hG) T _ _).1 (hrep k)).1
  refine le_antisymm ?_ (span_le_range ((HW l).W K 1 LL hG) T c ζ hp4 hpt hc0 hc1 π' hφπ b hbΔ hbu bL rep hrep hbrep)
  rintro _ ⟨d, rfl⟩
  rw [UniversalLiftFrames.Phi_apply]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (ModelFPf.valAt_mem ((HW l).W K 1 LL hG) T c hp4 hpt (hrN k))
end Formalism.MainNotions.N.Ln34.UniversalFiltration
