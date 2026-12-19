-- Prove2me | solution 1 for GlobalTheory.Ord2.grZero_of_grZero_dual1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:18:45.898439+00:00
-- url     : https://prove2.me/submissions/f48dca60-a855-41fd-b1a2-94c5fe512633

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrderStatement
import Definitions.hex_5b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerUnboundedOrderNonzeroOrdinaryClassStatement
import Definitions.hex_7d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishes
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_f5.hex_2f.Thm_GlobalTheory_T_dualSelmer_unbounded_order_nonzero_ordinaryClass
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_T_exists_dualSelmer_classes_unbounded_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
namespace GlobalTheory.Ord2
theorem _root_.solution : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω]
    [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l),
    Nf e S A W → GrZero (dual1 W) A → GrZero W A := by
  intro hL l _ Ω _ _ _ e S A W hN hD
  by_contra hW
  obtain ⟨c, hc, hm⟩ := GlobalTheory.T.exists_dualSelmer_classes_unbounded_order hL l Ω e S A W hN hW
  exact GlobalTheory.T.dualSelmer_unbounded_order_nonzero_ordinaryClass hL l Ω e S A W hN c hc hm hD
end GlobalTheory.Ord2
