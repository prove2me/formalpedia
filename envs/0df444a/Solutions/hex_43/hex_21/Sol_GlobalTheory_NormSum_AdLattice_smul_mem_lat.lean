-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.smul_mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:44:28.274451+00:00
-- url     : https://prove2.me/submissions/f47975c4-d995-46d0-87e4-eb5edd4c7a33

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_d8.hex_ab.Thm_GlobalTheory_NormSum_AdLattice_mulVec_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution {g g' : GL n 𝒜} (s : ℕ)
    (h : ∀ i j, (s : 𝒜) * ((g'⁻¹ * g : GL n 𝒜) : Matrix n n 𝒜) i j ∈ 𝒮) {x : n → E} (hx : x ∈ lat g) :
    (s : E) • x ∈ lat g' := by
  rw [mem_lat] at hx ⊢
  intro i
  have := mulVec_int (M := (s : 𝒜) • ((g'⁻¹ * g : GL n 𝒜) : Matrix n n 𝒜)) h hx i
  rw [smul_mulVec, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right, ← mulVec_smul] at this
  have e : (fun j => ι (((s : E) • x) j)) = (s : 𝒜) • fun j => ι (x j) := by
    funext j
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_natCast]
  rw [e]
  exact this
end GlobalTheory.NormSum.AdLattice
