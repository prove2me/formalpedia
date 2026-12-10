-- Prove2me | solution 1 for Formalism.L2.Col.tam_dnL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:45:43.320081+00:00
-- url     : https://prove2.me/submissions/bb39e20d-38f2-4906-981d-ff363a2ad195

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_3e.hex_45.Thm_Formalism_L2_Col_DecoSet_dnL_val
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_09.hex_99.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_self
import Theorems.hex_00.hex_f0.Thm_Formalism_L2_Col_tud_locP_L
import Theorems.hex_9e.hex_d5.Thm_Formalism_L2_Col_tud_sameOff_dn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
include hc
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (d : DecoSet E n ST SG) (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P)
    {a : 𝓞 E} (ha : SepElt ST a) (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)) (hg : g ≠ 0) :
    Deco.SameOff ST SG v d.1 (d.dnL P g).1 ∧
      localization₂ P.1.asIdeal (d.dnL P g).1.Lsh = localization₂ P.1.asIdeal d.1.L ∧
      (∀ y, (d.dnL P g).1.f P y = modP.ext P.1 (d.1.kerAt P) g y) ∧
      ∀ P' : ST, P' ≠ P → (d.dnL P g).1.f P' = d.1.f P' := by
  classical
  have hd₁ := d.dnL_val P hP hg
  refine ⟨tud_sameOff_dn hc d P hP hg hov, ?_, fun y => ?_, fun P' hP' => ?_⟩
  · rw [(d.dnL P g).2.locP_Lsh ha P, show (d.dnL P g).1.N = d.1.dnN P from congrArg Deco.N hd₁,
      (d.2.dnN_spec P hP.ne).2.2.2, ← d.2.locP_LshKer_self ha P, tud_locP_L ha]
  · rw [hd₁]
    show Function.update d.1.f P _ P _ = _
    rw [Function.update_self]
  · rw [hd₁]
    show Function.update d.1.f P _ P' = _
    rw [Function.update_of_ne hP']
end Formalism.L2.Col
