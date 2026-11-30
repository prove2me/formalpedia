-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.conj_smul_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:30.519955+00:00
-- url     : https://prove2.me/submissions/0a2e5d9b-609e-4028-a33c-0ad35d135573

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_89.hex_8a.Thm_GlobalTheory_NormSum_VacInt_moves_all
import Theorems.hex_25.hex_fc.Thm_GlobalTheory_NormSum_VacInt_conj_comm
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (D : D7) {q : ℕ} (hq : q.Prime) (h : ¬ InertQ D q) (I : Ideal (𝓞 D.host.E)) (hI : I.IsPrime)
    (hqI : (q : 𝓞 D.host.E) ∈ I) : D.host.conj • I ≠ I := by
  haveI : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  unfold InertQ at h
  push Not at h
  obtain ⟨P, hP, -, hqP, hne⟩ := h
  exact moves_all _ (conj_comm D) hq hP hI hqP hqI hne
end GlobalTheory.NormSum.VacInt
