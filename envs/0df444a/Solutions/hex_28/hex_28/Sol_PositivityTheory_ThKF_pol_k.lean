-- Prove2me | solution 1 for PositivityTheory.ThKF.pol_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:33.055613+00:00
-- url     : https://prove2.me/submissions/db386523-3638-4552-ad22-25f365119716

import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hQ : ArchUniq) (hp : IsPair B M χX χW om r s r' s') {k k'} (hk : k ∈ KInf σ X B.emb)
    (hk' : k' ∈ KInf σ W B.emb) {f} (hf : f ∈ M.Pol B.ψ B.emb) :
    ∃ g ∈ M.Pol B.ψ B.emb, ∀ g' : SInf F _, Acts (evI F) (om (k, k')) f g' ↔ g' = g := by
  obtain ⟨T, h1, h2⟩ := hO F E σ B n d X W M χX χW om r s r' s' hp k hk.1 k' hk'.1
  exact ⟨T f, h2 hk hk' f hf, fun g' => ⟨fun h => (hQ F _ f g' _).1 _ h (h1.2 f), fun h => h ▸ h1.2 f⟩⟩
end PositivityTheory.ThKF
