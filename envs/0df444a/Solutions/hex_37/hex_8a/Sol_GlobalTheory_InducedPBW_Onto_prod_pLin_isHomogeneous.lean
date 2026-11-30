-- Prove2me | solution 1 for GlobalTheory.InducedPBW.Onto.prod_pLin_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:56:38.606204+00:00
-- url     : https://prove2.me/submissions/24415655-4efd-4dd0-ace2-32c5e9108adb

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_InducedPBW_Onto_pLin_isHomogeneous
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Onto
namespace GlobalTheory.InducedPBW.Onto
theorem _root_.solution {p q : ℕ} (l : List (Mat p q)) :
    (l.map pLin).prod.IsHomogeneous l.length := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil]
    exact MvPolynomial.isHomogeneous_one _ _
  | cons Z l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact (pLin_isHomogeneous Z).mul ih
end GlobalTheory.InducedPBW.Onto
