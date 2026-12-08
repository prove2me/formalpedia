-- Prove2me | solution 1 for GlobalTheory.IwaPlace.SDBasis.exists_basis_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:08:14.148005+00:00
-- url     : https://prove2.me/submissions/5f0b914a-d2ea-4800-98d4-c709ba763c49

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_c0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMemStatement
import Definitions.hex_88.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegralStatement
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStableStatement
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceBasisGramIntegralInvertiblStatement
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnimodularBasisSelfDualLatticeAtPlace
import Theorems.hex_f6.hex_75.Thm_GlobalTheory_T_exists_integralBasis_of_latticeAtPlace_stable
import Theorems.hex_b2.hex_bd.Thm_GlobalTheory_T_exists_nat_mul_selfDualLatticeAtPlace_integral
import Theorems.hex_99.hex_fa.Thm_GlobalTheory_T_selfDualLatticeAtPlace_basis_gram_integral_invertible
import Theorems.hex_f0.hex_6e.Thm_GlobalTheory_T_selfDualLatticeAtPlace_smul_integral_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SDBasis
namespace GlobalTheory.IwaPlace.SDBasis
theorem _root_.solution : ∀ (D : D7) (S : HSp D) (v : Pl D) (ε : AE D) (Λ : AddSubgroup (Fin S.rank → AE D)), Tame D v → ε * ε = ε → cA D ε = ε → ε ∈ intAt D (· = v) → (∀ a, a ∈ idAt D (· = v) ↔ ε * a = a) → IsSDAt S v Λ → ∃ β β' : Matrix (Fin S.rank) (Fin S.rank) (AE D), (∀ i j, β i j ∈ idAt D (· = v)) ∧ (∀ i j, β' i j ∈ idAt D (· = v)) ∧ β * β' = ε • (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) ∧ β' * β = ε • (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) ∧ (∀ y : Fin S.rank → AE D, (∀ i, y i ∈ idAt D (· = v)) → (y ∈ Λ ↔ ∀ i, (β' *ᵥ y) i ∈ intAt D (· = v))) ∧ (∀ i j, (adj β * (gA S * β)) i j ∈ intAt D (· = v)) ∧ (∀ i j, cA D ((adj β * (gA S * β)) i j) = (adj β * (gA S * β)) j i) ∧ ∃ H' : Matrix (Fin S.rank) (Fin S.rank) (AE D), (∀ i j, H' i j ∈ intAt D (· = v)) ∧ adj β * (gA S * β) * H' = ε • (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) := by
  intro D S v ε Λ hT hεε hcε hεO hε hΛ
  obtain ⟨β, β', hβ, hβ', h1, h2, h3⟩ :=
    GlobalTheory.T.exists_integralBasis_of_latticeAtPlace_stable D S.rank v ε Λ hT hεε hcε hεO hε hΛ.1 (GlobalTheory.T.selfDualLatticeAtPlace_smul_integral_mem D S v Λ hΛ) hΛ.2.1 (GlobalTheory.T.exists_nat_mul_selfDualLatticeAtPlace_integral D S v Λ hΛ)
  exact ⟨β, β', hβ, hβ', h1, h2, h3, GlobalTheory.T.selfDualLatticeAtPlace_basis_gram_integral_invertible D S v ε Λ β β' hεε hcε hεO hε hΛ hβ hβ' h1 h2 h3⟩
end GlobalTheory.IwaPlace.SDBasis
