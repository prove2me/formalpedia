-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.under_ne_of_vT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:10:41.578955+00:00
-- url     : https://prove2.me/submissions/678e47b6-c808-4589-b8da-e15087f7746d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_14.hex_db.Thm_GlobalTheory_Mem_Col2_TC_GLev0_T_notMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (u : B.Word) (i : Fin 2) {v : HeightOneSpectrum (𝓞 B.host.F)} (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal)
    {P : HeightOneSpectrum (𝓞 B.host.E)} (hP : P ∈ (B.primes X).vT u) : P.under (𝓞 B.host.F) ≠ v := by
  rintro rfl
  have hPr := (BasePrimes.primes_ok B X).1
  have h1 : (B.primes X).piT u ∈ P.asIdeal := by
    have h0 : (B.primes X).piT u ≠ 0 := fun h0 => by
      have := hPr.piT_norm u
      rw [h0, zero_mul] at this
      exact (hPr.T_prime u).ne_zero (Nat.cast_eq_zero.1 this.symm)
    exact (Formalism.L2.Col.mem_divs h0 P).1 hP
  have h2 : ((B.primes X).T u : 𝓞 B.fields.E) ∈ P.asIdeal := by
    rw [← hPr.piT_norm u]; exact Ideal.mul_mem_right _ _ h1
  refine T_notMem X u i h ?_
  show (B.T u : 𝓞 B.host.F) ∈ P.asIdeal.comap (algebraMap (𝓞 B.host.F) (𝓞 B.host.E))
  rw [Ideal.mem_comap, map_natCast]
  exact h2
end GlobalTheory.Mem.Col2.TC.GLev0
