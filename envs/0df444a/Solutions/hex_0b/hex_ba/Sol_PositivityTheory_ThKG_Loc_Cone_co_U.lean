-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.co_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:31.416366+00:00
-- url     : https://prove2.me/submissions/deb50c1d-3b69-40ab-868a-0a2e6bc4db60

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_f9.hex_a3.Thm_PositivityTheory_ThKG_Loc_Cone_ua_top
import Theorems.hex_e9.hex_76.Thm_PositivityTheory_ThKG_Loc_Cone_borelUA
import Theorems.hex_f0.hex_5a.Thm_PositivityTheory_ThKG_Loc_Cone_sysU
import Theorems.hex_42.hex_89.Thm_PositivityTheory_ThKG_Fub_Sys_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {B : Base F E} {X : Spc F E n} {K : Subgroup (UA σ X.J)} (hK : IsStab B K) (hc : IsCompact (K : Set (UA σ X.J)))
    {a : AF F} (ha : Gd a) : CO (PU σ X.J) K Set.univ a := by
  haveI := (ua_top (σ := σ) X.J).1
  haveI := (ua_top (σ := σ) X.J).2
  haveI := borelUA (σ := σ) X.J
  haveI : CompactSpace (part (PU σ X.J) K a) :=
    isCompact_iff_compactSpace.1 (hc.of_isClosed_subset ((sysU hK hc).closed ha) fun _ h => h.1)
  exact ⟨isCompact_univ, isOpen_univ⟩
end PositivityTheory.ThKG.Loc.Cone
