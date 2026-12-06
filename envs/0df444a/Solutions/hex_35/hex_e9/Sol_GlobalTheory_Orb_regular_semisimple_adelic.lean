-- Prove2me | solution 1 for GlobalTheory.Orb.regular_semisimple_adelic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:34:56.456187+00:00
-- url     : https://prove2.me/submissions/ccabc236-d5d6-46c7-b619-6ddb8057e034

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_5e.hex_4e.Thm_GlobalTheory_Orb_eventually_conj_mem_stabLoc
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_Orb_isProperOrbit_GAd_of_local
import Theorems.hex_c2.hex_4b.Thm_GlobalTheory_Orb_isProperOrbit_GArch
import Theorems.hex_f6.hex_56.Thm_GlobalTheory_Orb_isProperOrbit_GLoc
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_Orb_isRegSS_projArch_ratEmb
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_Orb_isRegSS_proj_ratEmb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct Matrix RestrictedProduct
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
end GlobalTheory.AdelicU
end
end
section
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem isProperOrbit_ratEmb (h : IsCMExt F E σ) (hJ : IsHermND σ J) {γ : GRat σ J} (hγ : IsRegSS γ.1.1) :
    IsProperOrbit (cent (ratEmb σ J γ)) (ratEmb σ J γ) :=
  have := isLattice_stdLattice (E := E) (n := n)
  isProperOrbit_GAd_of_local (stdLattice E n) (eventually_conj_mem_stabLoc h hJ _ hγ)
    (fun w => isProperOrbit_GArch h hJ (isRegSS_projArch_ratEmb hγ w))
    fun v => isProperOrbit_GLoc h hJ (isRegSS_proj_ratEmb hγ v)
end Points
end GlobalTheory.Orb
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (L : Submodule (𝓞 E) (Fin n → E))
    [Submodule.IsLattice E L] (γ : GRat σ J) (hγ : IsRegSS γ.1.1) :
    (∀ᶠ v in cofinite, {x | x⁻¹ * proj σ J v (ratEmb σ J γ) * x ∈ stabLoc σ J L v} =
      (cent (proj σ J v (ratEmb σ J γ)) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v))) ∧
    IsProperOrbit (cent (ratEmb σ J γ)) (ratEmb σ J γ) := by
  exact ⟨eventually_conj_mem_stabLoc h hJ L hγ, isProperOrbit_ratEmb h hJ hγ⟩
