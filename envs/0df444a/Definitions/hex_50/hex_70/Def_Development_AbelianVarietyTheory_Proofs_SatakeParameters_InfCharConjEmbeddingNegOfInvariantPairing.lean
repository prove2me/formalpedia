-- Prove2me | Definitions.hex_50.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfCharConjEmbeddingNegOfInvariantPairing
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfCharConjEmbeddingNegOfInvariantPairing
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:38:56.444336+00:00
-- url     : https://prove2.me/theorems/50701ed2-63c1-5870-9af4-9cafd8b0ba56
-- title:
--   Inf Char Conj Embedding Neg Of Invariant Pairing
-- statement:
--   Definitions and structural lemmas for Inf Char Conj Embedding Neg Of Invariant Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InfCharConjEmbeddingNegOfInvariantPairing.lean

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Published GlobalTheory.TheRec GlobalTheory.ContraPair
noncomputable section
namespace GlobalTheory.CapPair
open Formalism.REAL Formalism.HermitianLatticeCounting.P MulOpposite
section Algebra
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
end Algebra
def adjPairs {M : Type} [AddCommGroup M] [Module ℂ M] (V W : Submodule ℂ M) (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) :
    Subalgebra ℂ (Module.End ℂ M × (Module.End ℂ M)ᵐᵒᵖ) where
  carrier := {z | ∀ (φ : V) (ψ : W), ∃ (h : z.1 φ.1 ∈ V) (h' : z.2.unop ψ.1 ∈ W), B ⟨_, h⟩ ψ = B φ ⟨_, h'⟩}
  mul_mem' {x y} hx hy φ ψ := by
    obtain ⟨h1, -, -⟩ := hy φ ψ
    obtain ⟨h2, h3, e1⟩ := hx ⟨_, h1⟩ ψ
    obtain ⟨_, h4, e2⟩ := hy φ ⟨_, h3⟩
    exact ⟨h2, h4, e1.trans e2⟩
  add_mem' {x y} hx hy φ ψ := by
    obtain ⟨h1, h2, e1⟩ := hx φ ψ
    obtain ⟨h3, h4, e2⟩ := hy φ ψ
    refine ⟨add_mem h1 h3, add_mem h2 h4, ?_⟩
    change B (⟨_, h1⟩ + ⟨_, h3⟩) ψ = B φ (⟨_, h2⟩ + ⟨_, h4⟩)
    rw [map_add, LinearMap.add_apply, map_add, e1, e2]
  algebraMap_mem' c φ ψ := by
    refine ⟨V.smul_mem c φ.2, W.smul_mem c ψ.2, ?_⟩
    change B (c • φ) ψ = B φ (c • ψ)
    rw [map_smul, map_smul, LinearMap.smul_apply]
end GlobalTheory.CapPair
end


