-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.SplitChar.exists_of_isMu0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:16:09.095298+00:00
-- url     : https://prove2.me/submissions/99d23d79-9293-4521-b915-896eb4d13cef

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_2e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMuZeroCharactersOfSplitTypePrimesAl
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.KDVal GlobalTheory.Mem.LocTriv GlobalTheory.NormSum.UnramHecke
open scoped Pointwise
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Col2.SplitChar
variable (D : D7)
variable {D}
namespace GlobalTheory.Mem.Col2.SplitChar
theorem _root_.solution {N : ℕ} (hN : Even N) {P : PiBar D.host} {W : Omg D.host} {e : D.R.Psi → ℚ} {j : ℕ}
    {μ : HChar D.host.E} (h : IsMu0 P W e j μ) (he : ∀ g, ∃ z : ℤ, e g = z) :
    ∃ χ : HeckeU D N, χ.f = μ.1.comp (finIdl D) ∧ ∀ τ, (χ.n τ : ℚ) = -2 * e (D.eTau τ) := by
  obtain ⟨n, hn, hi⟩ := h.inf
  refine ⟨ofHChar N μ n h.unitary h.triv hi h.unr h.tame fun g => ?_, rfl, fun τ => ?_⟩
  · obtain ⟨z, hz⟩ := he g
    have h1 : n g = -z + -z := by
      have : (n g : ℚ) = 2 * -e g := hn g
      rw [hz] at this
      exact_mod_cast (by rw [this]; ring : (n g : ℚ) = -z + -z)
    exact Even.sub ⟨_, h1⟩ ((Int.even_coe_nat N).2 hN)
  · exact (hn _).trans (by ring)
end GlobalTheory.Mem.Col2.SplitChar
