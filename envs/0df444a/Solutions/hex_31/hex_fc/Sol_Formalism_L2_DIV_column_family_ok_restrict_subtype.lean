-- Prove2me | solution 1 for Formalism.L2.DIV.column_family_ok_restrict_subtype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:56:37.858972+00:00
-- url     : https://prove2.me/submissions/c85a461f-0dd7-4fe0-908d-b1234661fae1

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_4b.hex_1c.Thm_Formalism_L2_DIV_DefFam3_comap_ok_of_injective
import Theorems.hex_0e.hex_d6.Thm_Formalism_L2_DIV_TupF_incl_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
include h
namespace Formalism.L2.DIV
theorem _root_.solution {s : ℕ} (hO : (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).Ok3 s) :
    (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).Ok3 s := by
  exact DefFam3.comap_ok_of_injective _ hO (TupF.incl_injective h) (mu0F TU)
end Formalism.L2.DIV
