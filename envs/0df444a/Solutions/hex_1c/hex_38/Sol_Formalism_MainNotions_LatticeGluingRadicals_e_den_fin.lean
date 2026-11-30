-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.e_den_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:06:02.299478+00:00
-- url     : https://prove2.me/submissions/aeccc672-5903-40b1-b503-e27ee35e44e6

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_cd.hex_97.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {W : Type*} [AddCommGroup W] [Module (𝓞 E) W] (g : ℕ) (hg : 0 < g) {ι : Type*}
    [Fintype ι] (M : ι → Submodule (𝓞 E) W) (x : ι → W)
    (h : ∀ i, ∀ P : HeightOneSpectrum (𝓞 E), ((g : 𝓞 E) ∈ P.asIdeal) →
      x i ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (M i))) :
    ∃ s : 𝓞 E, s - 1 ∈ Ideal.span {(g : 𝓞 E)} ∧ ∀ i, s • x i ∈ M i := by
  choose s hs1 hs2 using fun i => e_den g hg (M i) (x i) (h i)
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [← Ideal.Quotient.eq, map_prod, map_one]
    apply Finset.prod_eq_one
    intro i _
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(g : 𝓞 E)})), Ideal.Quotient.eq]
    exact hs1 i
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    rw [ht, mul_comm, mul_smul]
    exact (M i).smul_mem _ (hs2 i)
end Formalism.MainNotions.LatticeGluingRadicals
