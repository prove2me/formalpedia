-- Prove2me | Definitions.hex_3c.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_DictKAOfParts
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_DictKAOfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:21:03.818597+00:00
-- url     : https://prove2.me/theorems/3cc4ce0c-cd2b-56c4-933d-bb9f9e2f49c2
-- title:
--   Dict KAOf Parts
-- statement:
--   Definitions and structural lemmas for Dict KAOf Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/DictKAOfParts.lean

import Definitions.hex_55.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_WhitKAOfGen
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.PfSWUS
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd
variable {D : D7} {n : ℕ}
def IsMonoFock (θ : InfFam D) (V : HSp D) (l : D.what₂.Tau → ℝ) (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (φ : Mx D V.rank n → ℂ) : Prop :=
  ∃ (e : D.what₂.Tau × Fin V.rank × Fin n × Bool →₀ ℕ) (c : ℂ)
    (g : (Fin V.rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ) (d : ℕ)
    (bs : Module.Basis (Fin d) D.host.F D.host.E)
    (gv : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F),
      (Fin n → Fin V.rank → HeckeCharacterZeroLocus.SiegelWeilU.Fv D.host.F v ⊗[D.host.F] D.host.E) → ℂ),
    HeckeCharacterZeroLocus.SiegelWeilU.IsPureFin bs (fun X => g fun i j => X j i) gv ∧
    φ = fun x => evalPoly (MvPolynomial.monomial e c) (fun τ => compAt θ τ x) * gauss V l s (fun τ => compAt θ τ x) *
      g (fun i j => finPart D (x i j))
def FockSplitK : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν Φ, Std D n V ψ χ θ μ ω H l s ν Φ → InRange V n →
  ∀ k ∈ K D n, ∃ (N : ℕ) (φs : Fin N → Mx D V.rank n → ℂ),
    (ω k Φ).1 = ∑ j, φs j ∧ ∀ j, IsMonoFock θ V l s (φs j)
def WhitTAdd : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν Φ, Std D n V ψ χ θ μ ω H l s ν Φ → InRange V n →
  ∀ (lam : Measure (hermA D n)) (𝓖 : Set (hermA D n)) (nb : hermA D n → G D n), CoefData nb lam 𝓖 →
  ∀ w : G D n, mat w = blk4 0 1 (-1) 0 → ∀ (β : HermE D n), β.1.det ≠ 0 → ∀ a : GL (Fin n) (AE D), ∀ g : G D n,
  ∀ (N : ℕ) (φs : Fin N → Mx D V.rank n → ℂ), (∀ j, IsMonoFock θ V l s (φs j)) →
    ∃ t : ℝ, ∀ z : ℂ, t < z.re →
      whitT ψ V μ lam nb w H (∑ j, φs j) (adj a.1 * β.1.map (incA D) * a.1) g z =
        ∑ j, whitT ψ V μ lam nb w H (φs j) (adj a.1 * β.1.map (incA D) * a.1) g z
def IfrBAdd : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν Φ, Std D n V ψ χ θ μ ω H l s ν Φ → InRange V n →
  ∀ (β : HermE D n), β.1.det ≠ 0 → ∀ a : GL (Fin n) (AE D),
  ∀ (N : ℕ) (φs : Fin N → Mx D V.rank n → ℂ), (∀ j, IsMonoFock θ V l s (φs j)) →
    IfrB V ν (fun x => (∑ j, φs j) (HMul.hMul x a.1)) β = ∑ j, IfrB V ν (fun x => φs j (HMul.hMul x a.1)) β
def MatchMono : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν Φ, Std D n V ψ χ θ μ ω H l s ν Φ → InRange V n →
  ∀ (lam : Measure (hermA D n)) (𝓖 : Set (hermA D n)) (nb : hermA D n → G D n), CoefData nb lam 𝓖 →
  ∀ w : G D n, mat w = blk4 0 1 (-1) 0 → ∀ (β : HermE D n), β.1.det ≠ 0 → ∀ a : GL (Fin n) (AE D), ∀ k ∈ K D n,
  ∀ φ : Mx D V.rank n → ℂ, IsMonoFock θ V l s φ →
    MatchGenA ψ V μ lam nb w H φ (adj a.1 * β.1.map (incA D) * a.1) k β
      (npow (absA D (Matrix.GeneralLinearGroup.det a)) ((V.rank : ℂ) - n) * IfrB V ν (fun x => φ (HMul.hMul x a.1)) β)
def DictKAOfParts : Prop := FockSplitK → WhitTAdd → IfrBAdd → MatchMono → DictKA
end PositivityTheory.PfSWUS
end


