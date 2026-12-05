-- Prove2me | solution 1 for GlobalTheory.TwistChoice.rankTie_of_choice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:43:49.11841+00:00
-- url     : https://prove2.me/submissions/32cc273e-a7d6-4d53-9145-0e3068416f24

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_29.hex_8b.Thm_Formalism_MainNotions_psiAt_psiAt
import Theorems.hex_32.hex_35.Thm_GlobalTheory_TwistChoice_baseChange_lattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution (C : NChoice D) (w : TwPl D) : RankTie (NChoicePack C w.1) (C.sd w.1) w.1 := by
  intro j h1 h2
  show _ = Module.finrank (FractionRing (D.ntw.Ok (C.twI w.1) (C.k' w.1))) (D.nexp.MtV (C.twI w.1) j (C.sd w.1) (C.k' w.1)
    (C.Q w.1) ((BlochKatoReduction.Gen.psiAt (C.sd w.1) (BlochKatoReduction.Gen.psiAt (C.sd w.1) (C.psi' w.1))).comp (D.ntw.art (C.twI w.1) (C.Q w.1))))
  rw [psiAt_psiAt, ← (baseChange_lattice (C.Oe_inj w.1) _ (D.nexp.MtLat_fg _ _ _ _ _ _) (D.nexp.MtLat_span _ _ _ _ _ _)).1]
  obtain ⟨h3, h4⟩ := C.eMt_basis w.1 j w.2 h1 h2 (Module.Free.chooseBasis _ _)
  rw [Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis _ _),
    Module.finrank_eq_nat_card_basis (Module.Basis.mk h3 h4.ge)]
