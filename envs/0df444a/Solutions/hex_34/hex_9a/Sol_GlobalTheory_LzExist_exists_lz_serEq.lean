-- Prove2me | solution 1 for GlobalTheory.LzExist.exists_lz_serEq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:14.715282+00:00
-- url     : https://prove2.me/submissions/9bab6bdf-95be-4f8b-886f-3e3f6d942b08

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_45.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteGroupDataSeriesIdempotentsLabelSums
import Theorems.hex_b2.hex_8e.Thm_GlobalTheory_LzExist_lzE_ser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.LzExist
theorem solution : ∀ D : D7, ∃ lz : ∀ k : Fin 2, PairedCharacterCondition.LzData (D.host.g k), SerEq D lz := by
  intro D
  refine ⟨fun k => haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩;
    lzE (D.host.g k) D.R.r (D.ntypes.eSer k), ?_⟩
  intro k f
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  exact lzE_ser _ _ _ (D.ntypes.eSer_idem k) (D.ntypes.eSer_central k) (D.ntypes.eSer_orth k)
    (D.ntypes.eSer_sum k) f
