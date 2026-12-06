-- Prove2me | solution 1 for GlobalTheory.ColumnUnramified.blochKatoFinite_trivialRep_unramified_columnPlaces
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:24:30.708039+00:00
-- url     : https://prove2.me/submissions/02601f31-9ebf-455b-aead-46fe103a5ef4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_e9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedTrivialLocalStatement
import Definitions.hex_42.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoFiniteTrivialRepUnramifiedColumnPlacesA
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_BridgeInertia_inertEq
import Theorems.hex_a3.hex_a3.Thm_GlobalTheory_T_unramified_trivial_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.ColumnUnramified
theorem solution : ∀ (D : D7) (i : D.nd.Loc) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i), Formalism.MainNotions.EmbeddingTypes.UnramifiedTrivialH1f (D := D) i dc := by
  intro D i dc w hw _ C
  rw [GlobalTheory.BridgeInertia.inertEq D i w hw]
  exact GlobalTheory.T.unramified_trivial_local (D.nd.l i) (D.loc (D.nd.l i)) (D.locA (D.nd.l i)) (D.locT (D.nd.l i))
    (D.nbr i w hw).Kw C.LL
