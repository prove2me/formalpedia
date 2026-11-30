-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:59.275773+00:00
-- url     : https://prove2.me/submissions/920c0921-8610-4ada-96f0-8f679bedc372

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_c0.hex_80.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hP : PrimeHyp D u (Tu D u')) (Λ : UnitaryVolumeMass.Lt D) (F : UnitaryVolumeMass.Fl D (Tu D u)) (F' : UnitaryVolumeMass.Fl D (Tu D u'))
    (hF : FixedHyp D Λ F) (hT : IsTerm Λ (gS D) F F') : (1 : ℝ) ≤ (iIdx Λ (gS D) F F' : ℝ) := by
  obtain ⟨hfin, _, _, _, φ, hφ, _⟩ := Formalism.MainNotions.LatticeGluingRadicals.lemma_one_section D u (Tu D u') Λ F F' hF hP hT
  have := hfin
  have : Finite (La Λ (gS D) F F' ⧸ (Thp Λ F F').comap (La Λ (gS D) F F').subtype) := Finite.of_injective φ hφ
  have : 0 < iIdx Λ (gS D) F F' := by
    unfold iIdx idx
    exact Nat.card_pos
  exact_mod_cast this
end Formalism.MainNotions.BridgeLemma₂
