-- Prove2me | solution 1 for Formalism.L2.Col.map_split_ColRamV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:05:02.530281+00:00
-- url     : https://prove2.me/submissions/97289ea9-f714-4cd7-9386-0bcfb08490af

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_e1.hex_af.Thm_Formalism_L2_Col_split_NmOp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u))) :
    letI : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
    (ColRamV W Ch u j).map (σ.split : ColV W Ch u j →ₗ[X.K] _) =
      RamFun.ramFun X.K (fun P : {P // P ∈ Pr.vT u} => (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
        ((colGSD W Ch u j).restr σ.T).EqFun := by
  let _ : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
  ext F
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine (Submodule.mem_iInf _).2 fun P => ?_
    show RamFun.nmF X.K _ P (σ.split φ) = 0
    rw [← split_NmOp, (mem_ColRamV W Ch u j φ).1 hφ P, map_zero]
  · intro hF
    refine ⟨σ.split.symm F, ?_, σ.split.apply_symm_apply F⟩
    show σ.split.symm F ∈ ColRamV W Ch u j
    rw [mem_ColRamV]
    intro P
    apply σ.split.injective
    rw [split_NmOp, σ.split.apply_symm_apply, map_zero]
    exact (Submodule.mem_iInf _).1 hF P
end Formalism.L2.Col
