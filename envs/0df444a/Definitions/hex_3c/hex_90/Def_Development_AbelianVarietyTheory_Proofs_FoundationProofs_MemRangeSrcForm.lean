-- Prove2me | Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:20:50.478689+00:00
-- url     : https://prove2.me/theorems/3c902afd-90bc-50c0-8eab-4cb1a97d3069
-- title:
--   Mem Range Src Form
-- statement:
--   Definitions and structural lemmas for Mem Range Src Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemRangeSrcForm.lean

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
namespace GlobalTheory.TraceIncl
section Level
variable {K G M : Type} [Field K] [NumberField K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
  (r : Representation K G M) (U : Subgroup G) (ψ : U →* Kˣ)
open Classical in

def invChar (g : G) : K := if hg : g ∈ U then (((ψ ⟨g, hg⟩)⁻¹ : Kˣ) : K) else 0
def trU : M →ₗ[K] M := ∑ g, invChar U ψ g • r g
end Level
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section FinalTheorems
variable (i : Fin D.R.m) (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ)
end FinalTheorems
section Real
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T0)
abbrev envV : Bridge.LevDat D (Vc D i) := levEnv (Vc D i) (R.βV i) (R.datVt i t)
abbrev presV : Bridge.ClassPres (Bridge.ratF (Vc D i)) (A.MtCSD i t) D.what₂.embLL (R.cV i).coef.ρ (envV R i t).J (envV R i t).χ :=
  (R.B.L i t).pres
def actS (g : G) : Ser R i →ₗ[ℂ] Ser R i := (actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g)).compLeft _
variable {R i t}
end Real
section Lattices
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
structure HidaSetting (R : RealDat D A Ks) (i : Fin D.R.m) (t : T0) : Prop where
  lev : R.toLevCh.Is A.μ0
  red : R.grp_red_L
  tie : R.fam_tie
  models : R.IsModels
  thP : R.IsThP
  unif : R.LUnif
  ext : ∃ v, IsExtVec (R.MW i (sg0 D A)) v
  act : (A.MtCSD i t).ActGood (A.leftGroupActionLift i t)
  typ : DatumType R i t
namespace HidaSetting
variable (h : HidaSetting R i t)
include h
end HidaSetting
end Lattices
section Comparison₂
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
section Local
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
  {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
  {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
  {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {inc : P →* G}
  {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
  {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
end Local
end Comparison₂
end GlobalTheory.TraceIncl


