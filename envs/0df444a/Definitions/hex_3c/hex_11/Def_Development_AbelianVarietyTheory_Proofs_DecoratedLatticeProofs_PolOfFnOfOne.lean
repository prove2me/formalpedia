-- Prove2me | Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:31:12.259357+00:00
-- url     : https://prove2.me/theorems/3c115463-cd92-503c-ad6c-ab4d425aab2b
-- title:
--   Pol Of Fn Of One
-- statement:
--   Definitions and structural lemmas for Pol Of Fn Of One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ba.hex_20.Thm_Formalism_FrobeniusOrbits_EFG_card_Psi
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_25.hex_48.Thm_GlobalTheory_MemLoc_KerAll_rt_pow
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_1b.hex_5a.Thm_P2M_Formalism_BasicNotions_Examples__card_Psi_819a12e66210
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KerDia.Eqv
section Chi
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.ChiIdeal GlobalTheory.Mem.Chr.DetOrd
open scoped nonZeroDivisors
end Chi
section Ana
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
attribute [local instance] GlobalTheory.Mem.Col2.starE
def carOf (B : GlobalTheory.Mem.Base) : Car := ⟨B.R, B.host, ⟨B.R.Psi, by
  rw [Formalism.BasicNotions.Examples₂.card_Psi, Ranks.f, Ranks.n]⟩, Equiv.refl _⟩
def seamC (B : GlobalTheory.Mem.Base) : Cd.Seam (carOf B) B.fields := ⟨RingEquiv.refl _, Equiv.refl _, B.embLL⟩
def vacC (B : GlobalTheory.Mem.Base) (J : AmbIn B.host) : Cd.Base (carOf B) ⊤ J.δ :=
  ⟨J.V.L, J.V.lat, J.V.ω₀, J.V.t0, J.V.γ₀, J.V.gC, J.V.gC_spec,
    ⟨J.V.kc.pp, J.V.kc.pp_over, J.V.kc.pi, J.V.kc.pi_gen, J.V.kc.gaP, J.V.kc.gaP_at, J.V.kc.rt, J.V.kc.rt_pow⟩⟩
end Ana
section Frames
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 MvPolynomial
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ)
def matAt {n : ℕ} (γ : GL (Fin n) E) (τ : ι) : Matrix (Fin n) (Fin n) ℂ := (γ : Matrix (Fin n) (Fin n) E).map (embAt σ emb τ)
def detPow {n : ℕ} (γ : GL (Fin n) E) (s : ι → ℤ) : ℂ := ∏ τ, embAt σ emb τ (γ : Matrix (Fin n) (Fin n) E).det ^ s τ
variable {n : ℕ}
def opOf {a b : ℕ} (s' s : ι → ℤ) (cD : ι → ℂ) (G : VCx ι a b → ℂ) (x : Fr emb σ a → ℂ) (y' : Fr emb σ b) : ℂ :=
  (∏ τ, deFr y' τ ^ s τ)⁻¹ * fnOf (Gr emb σ b) 0 1 (jetMap (jetC cD G) 0
    (polOf (Gr emb σ a) 0 (fr0 emb σ a) fun y => (∏ τ, deFr y τ ^ s' τ) * x y)) y'
end Frames
section Theta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ} (emb : ι → E →+* ℂ) (δ : ℂ)
  (d : ℕ) (sc : ℝ) (AA : Submodule (𝓞 E) E) (SS : Finset (HeightOneSpectrum (𝓞 E))) (N : Submodule (𝓞 E) (Sp E a))
  (N' : Submodule (𝓞 E) (Sp E b)) (c : ℕ)
end Theta
section Datum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
variable (Ch sel mu cst L u) in

abbrev St (j : ℕ) : GStep X.E X.K (R.N j) := stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u j
end Datum
section Scalar
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} (A : Amb X) {a b : ℕ} {Sa SB : Finset (HeightOneSpectrum (𝓞 X.E))}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ} {mI sS sT : SB → X.E → X.K}
end Scalar
section Main
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (h : I.Ok) (u : B.Word) (a : I.ι) (i : ℕ)
  {b : (I.stp u a i).β} {b' : (I.stp u a (i + 1)).β} (q : (I.stp u a i).D b) (q' : (I.stp u a (i + 1)).D b')
end Main
end GlobalTheory.KerDia.Eqv


