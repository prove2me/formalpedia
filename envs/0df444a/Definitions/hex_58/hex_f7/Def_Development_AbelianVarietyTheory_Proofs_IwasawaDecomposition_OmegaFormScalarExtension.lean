-- Prove2me | Definitions.hex_58.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormScalarExtension
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormScalarExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:02:52.666129+00:00
-- url     : https://prove2.me/theorems/58f7082f-52ac-5e86-ad51-e4ad77f2d5d1
-- title:
--   Omega Form Scalar Extension
-- statement:
--   Definitions and structural lemmas for Omega Form Scalar Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaFormScalarExtension.lean

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplittingStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstOrtho
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPointMovesAdelicThetaByDetCharacterStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormGaloisEquivariance
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef.FrameConst
variable {D : D7} {S T : HSp D} {r : ℕ}
section Geo
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ}
def IsPt (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S : HSp D) (hr : T.rank = r) (U : Unf Xo c σ r) (q : ℕ)
    (Z₀ : Fam T) (k : U.Comp) (x : Frame (U.X k).Ψ r) (h : GA D T) : Prop :=
  ∃ γ ∈ GQ T, ∃ (g : ℕ) (eT : D.what₂.Tau ≃ (U.X k).Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ)
    (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (hx : x ∈ (U.X k).dom),
    IsSet ψ θ S T hr (U.X k) eT bas ∧ Matched c σ (U.X k) idx e ∧ (U.X k).p0 = q ∧ SelfD (U.X k) (U.X k).Λ ∧
    GlobalTheory.OneMapRef.latW hr (U.X k).Λ = latG T (γ * h) ∧ x = frOf hr eT (mvZ θ (γ * h) Z₀) ∧
    letI : Algebra c.F ℂ := σ.toAlgebra
    ∃ (A : AnFib (U.X k) bas idx e x (U.X k).Λ (ptC U k ⟨x, hx⟩)) (th : (Fin g → ℂ) → ℂ),
      A.Reads 1 (ptC U k ⟨x, hx⟩).s th ∧ MeanOne (U.X k) bas idx x (U.X k).Λ th
end Geo
end GlobalTheory.OneMapRef.FrameConst
end


