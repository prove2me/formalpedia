-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.LocR.comap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:31:30.200789+00:00
-- url     : https://prove2.me/submissions/5d56a5a8-75cd-4935-b809-94a85c2d0e27

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_dd.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizableStatement
import Definitions.hex_db.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsRealDifferentGeneratorStatement
import Definitions.hex_cd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominatorStatement
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConjStatement
import Definitions.hex_e5.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDeterminantLogDifferentStatement
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_2c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBound
import Theorems.hex_1a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LocR_isUnit_natCast_loc
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LocR_exists_natCast_mul_eq
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LocR
open NumberField
variable (E : Type) [Field E] [NumberField E]
variable {E}
variable (E)
variable {E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.LocR
theorem _root_.solution {ℓ : Nat.Primes} {m m' : Ideal (locRing E ℓ)} (hm' : m'.IsPrime) (hm : m.IsPrime)
    (h : m.comap (ofInt ℓ) = m'.comap (ofInt ℓ)) : m ≤ m' := by
  intro x hx
  obtain ⟨n, a, hn, e⟩ := exists_natCast_mul_eq x
  have h1 : a ∈ m.comap (ofInt ℓ) := by
    rw [Ideal.mem_comap, ← e]
    exact m.mul_mem_left _ hx
  rw [h, Ideal.mem_comap, ← e] at h1
  exact (hm'.mem_or_mem h1).resolve_left fun h2 => hm'.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (isUnit_natCast_loc hn))
end GlobalTheory.CompanionTheory.Ar.Fl.LocR
