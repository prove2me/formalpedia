-- Prove2me | Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
-- name    : Formalism_LocalToGlobal_Columns_ChainTwFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:42:04.96655+00:00
-- url     : https://prove2.me/theorems/81f64f14-f265-542a-b012-e53fbfe034c9
-- title:
--   Chain Tw Fin
-- statement:
--   Definitions and structural lemmas for Chain Tw Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFin.lean

import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_64.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_approx_local
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Approx
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
theorem tfApprox (a : E) (ha : P.valuation E a ≤ 1) (N : ℕ) : ∃ r : 𝓞 E, P.valuation E (a - algebraMap (𝓞 E) E r) ≤ WithZero.exp (-(N : ℤ)) := by
  have hPN : P.asIdeal ^ N ≠ ⊥ := by
    first
      | exact pow_ne_zero _ P.ne_bot
  obtain ⟨t, htP, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPN
  have hc : algebraMap E (P.adicCompletion E) a ∈ P.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact ha
  obtain ⟨r, hr⟩ := Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.AdeleIntA.exists_approx_local P
    (algebraMap E (P.adicCompletion E) a) hc t ht0
  refine ⟨r, ?_⟩
  rw [← map_sub] at hr
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hr
  exact hr.trans ((HeightOneSpectrum.intValuation_le_pow_iff_mem P t N).mpr htP)
end Approx
section Idx
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (N : ℕ)
def tfRed (g : ↥(GLint E n P)) : Fin n → Fin n → 𝓞 E ⧸ P.asIdeal ^ N := fun i j =>
  Ideal.Quotient.mk _ (tfApprox P _ (qsp_entry_int P g i j) N).choose
end Idx
section Pi
end Pi
section Fam
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 E))} (Θ : LevQFam E K n Q)
end Fam
section Tw
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ)
  (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
end Tw
end Formalism.L2.Col


