-- Prove2me | solution 1 for GlobalTheory.TorCompact.normBounded
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:14.944697+00:00
-- url     : https://prove2.me/submissions/b96b05a9-dade-40e4-88bd-3eddb20de353

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_RegSS_fieldUnitBounded_of_packing
import Theorems.hex_40.hex_5b.Thm_GlobalTheory_RegSS_normOfUnitBounded_of_tensorLattice
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_RegSS_normOnePacking
import Theorems.hex_28.hex_08.Thm_GlobalTheory_RegSSLattice_tensorLattice
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_TorCompact_sigma_invol
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem star'_star' (h : IsCMExt F E σ) (P : PPol σ r) (x : Fld P) : star' P (star' P x) = x := by
  have hE : ∀ e : E, star' P (star' P (algebraMap E (Fld P) e)) = algebraMap E (Fld P) e := by
    intro e
    rw [star'_algebraMap, star'_algebraMap, sigma_invol h]
  have hα : star' P (star' P (alpha P)) = alpha P := by
    rw [star'_alpha, map_inv₀, star'_alpha, inv_inv]
  obtain ⟨p, rfl⟩ : ∃ p, AdjoinRoot.mk P.1 p = x := AdjoinRoot.mk_surjective x
  let g : Fld P →+* Fld P := ((star' P).comp (star' P)).toRingHom
  have hg : g.comp (algebraMap E (Fld P)) = algebraMap E (Fld P) := RingHom.ext hE
  have hgα : g (alpha P) = alpha P := hα
  have key : AdjoinRoot.mk P.1 p = Polynomial.eval₂ (algebraMap E (Fld P)) (alpha P) p := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
    rfl
  change g (AdjoinRoot.mk P.1 p) = AdjoinRoot.mk P.1 p
  rw [key, Polynomial.hom_eval₂, hg, hgα]
end GlobalTheory.TorCompact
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem solution (h : IsCMExt F E σ) (P : PPol σ r) : GlobalTheory.RegSS.NormBounded F (Fld P) (star' P) := by
  exact GlobalTheory.RegSS.normOfUnitBounded_of_tensorLattice GlobalTheory.RegSSLattice.tensorLattice F (Fld P) (star' P)
    (GlobalTheory.RegSS.fieldUnitBounded_of_packing GlobalTheory.RegSS.normOnePacking GlobalTheory.RegSSLattice.tensorLattice
      F (Fld P) (star' P) (Field.toIsField _) (star'_star' h P))
