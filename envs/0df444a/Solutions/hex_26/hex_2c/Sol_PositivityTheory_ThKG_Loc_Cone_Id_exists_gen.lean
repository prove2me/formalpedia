-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:19.653475+00:00
-- url     : https://prove2.me/submissions/abaa0d53-a7a4-4717-97e0-6ed1716966a3

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ac.hex_48.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem
import Theorems.hex_a7.hex_5b.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem_ne
import Theorems.hex_54.hex_a6.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_prod
import Theorems.hex_02.hex_fb.Thm_PositivityTheory_ThKG_Loc_Cone_Id_ext_cp
import Theorems.hex_cf.hex_c3.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inf_idem
import Theorems.hex_98.hex_2b.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inf_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (hσ : ∀ x, σ (σ x) = x)
theorem solution {P : Finset (Pl F)} {𝔞 : FI E} (h : Pr P 𝔞) : ∃ T l, Gen P 𝔞 T l := by
  classical
  have hf : {w : HeightOneSpectrum (𝓞 E) | count E w 𝔞 ≠ 0}.Finite := FractionalIdeal.finite_factors 𝔞
  refine ⟨hf.toFinset.image fun w => w.under (𝓞 F), ∏ w ∈ hf.toFinset, locIdele F w (atFin w (unif w) ^ count E w 𝔞),
    fun v hv hP => ?_, inf_prod _ _, fun v hv => ext_cp (by rw [_root_.PositivityTheory.ThKG.Loc.Cone.Id.inf_idem, _root_.PositivityTheory.ThKG.Loc.Cone.Id.inf_idem]) fun w => ?_, fun w => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact hf.mem_toFinset.1 hw (h w hP)
  · by_cases hw : w.under (𝓞 F) = v
    · rw [cp_idem hw, cp_idem hw, cp_prod, if_neg fun hm => hv (Finset.mem_image.2 ⟨w, hm, hw⟩), map_one]
    · rw [cp_idem_ne hw, cp_idem_ne hw]
  · rw [cp_prod]
    split_ifs with hw
    · have := unif_spec w
      unfold IsUnifAt at this
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, this, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
    · have : count E w 𝔞 = 0 := by by_contra hn; exact hw (hf.mem_toFinset.2 hn)
      simp [this]
