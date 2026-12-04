-- Prove2me | Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:52:33.272869+00:00
-- url     : https://prove2.me/theorems/0364e648-2062-59d1-9d19-9aa2a4b1dbf5
-- title:
--   Narrow Jet Moments
-- statement:
--   Definitions and structural lemmas for Narrow Jet Moments, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NarrowJetMoments.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
section Notions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
end Notions
section Closure
variable {p : ℕ} [Fact p.Prime]
variable {X : Fields} {a b : ℕ}
end Closure
section Data
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
  {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)}
end Data
section Datum
variable {X : Fields} {a b : ℕ} {SB Sall : Finset (HeightOneSpectrum (𝓞 X.E))} {T cA cB' : ℕ}
  {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} {w : HeightOneSpectrum (𝓞 X.K)}
variable (A : Amb X)
end Datum
section Clause
variable {X : Fields} (A : Amb X) (Pr : Primes X) (u : Pr.Word) {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 X.K))
  (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) {a b : ℕ} (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
  {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG')
def ConclA (cA cB : ℕ) (Ξ₀ : HomE X.E a b → X.K) : Prop :=
  (seenBarC Pr u w →
    JetSumTable.InIntClosure (JetSumTable.suppBar d.1 d'.1) (JetSumTable.ptTab ι uu)
      (JetSumTable.RatIdx A Sall cA cB d.1.N d'.1.N fun x => phiT X.K d.1 d'.1 x * Ξ₀ x)
      fun m => ι (JetSumTable.jetSum A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Ξ₀ x) m)) ∧
  (seenC Pr u w →
    JetSumTable.InIntClosure (JetSumTable.suppP d.1 d'.1) (fun x m => ((p : ℂ_[p]) ^ (X.f * a))⁻¹ * JetSumTable.ptTab ι uu x m)
      (JetSumTable.RatIdx A Sall cA cB d.1.N d'.1.N fun x => phiT X.K d.1 d'.1 x * Ξ₀ x)
      fun m => ι (JetSumTable.jetSum A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Ξ₀ x) m))
def ConclB (cA cB : ℕ) (Φ : HomE X.E a b → X.K) : Prop :=
  (seenBarC Pr u w →
    StandardKernelAtTorus.InMomClosure {m | StandardKernelAtTorus.RatAt A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m}
      (fun m => ι (StandardKernelAtTorus.kerTable A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m))
      1 (StandardKernelAtTorus.suppPts d.1 d'.1) (StandardKernelAtTorus.diracMom ι uu)) ∧
  (seenC Pr u w →
    StandardKernelAtTorus.InMomClosure {m | StandardKernelAtTorus.RatAt A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m}
      (fun m => ι (StandardKernelAtTorus.kerTable A Sall cA cB d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m))
      (((p : ℂ_[p]) ^ (X.f * a))⁻¹) (StandardKernelAtTorus.dualPts d.1 d'.1) (StandardKernelAtTorus.diracMom ι uu))
def ClauseA (cA cB' : ℕ) : Prop :=
  ∀ Ξ₀, JetSumTable.OffDatum cA (Pr.T u * cB') d.1.N d'.1.N SB w Ξ₀ → ConclA A Pr u w ι uu Sall d d' cA (Pr.T u * cB') Ξ₀
def ClauseB (cA cB' : ℕ) : Prop :=
  ∀ Φ, StandardKernelAtTorus.DatumOffT SB Sall cA cB' d.1.N d'.1.N w Φ → ConclB A Pr u w ι uu Sall d d' cA (Pr.T u * cB') Φ
end Clause
section Bad
variable {E : Type} [Field E] [NumberField E]
variable {X : Fields}
variable {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
end Bad
def NarrowB : Prop :=
  ∀ (D : Dat), D.Ok →
  ∀ (H : D7) (s : Seam H D.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (B : Base H cc δ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ),
    JetSumTable.AnaOk D s cc δ χ cD →
    ∀ (u : D.Pr.Word) [Fact (D.Pr.T u).Prime], Nat.Coprime (Ideal.absNorm cc) (D.Pr.T u) →
    ∀ (w : HeightOneSpectrum (𝓞 D.X.K)) (ι : D.X.K →+* ℂ_[D.Pr.T u]), StandardKernelAtTorus.Induces ι w →
      ∃ un : D.X.Tau → ℂ_[D.Pr.T u], (∀ τ, ‖un τ‖ = 1) ∧
        ∀ (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)) (S : Set ℕ) (mu : Tup D.X.F D.X.E D.X.K S)
          (cst : LocCst D.X (rowSG D.Pr sel mu)),
          IsSel D.X sel → hostS H.host.q H.host.d (D.Pr.g 0) (D.Pr.g 1) (Set.range D.Pr.T) ⊆ S →
          (∀ P ∈ rowSG D.Pr sel mu, Nat.Coprime (Ideal.absNorm cc) (qOf P)) →
          ∀ (i b : ℕ), i < D.R.m → b = D.R.N (i + 1) →
          ∀ (SG SG' : Finset (HeightOneSpectrum (𝓞 D.X.E)))
            (d : DecoSet D.X.E (D.R.N i) (D.Pr.vT u) SG) (d' : DecoSet D.X.E b (D.Pr.vT u) SG'),
            StandardKernelAtTorus.StdAtT d.1 → StandardKernelAtTorus.StdAtT d'.1 →
            ClauseB (ambOf s B χ cD) D.Pr u w ι un (rowSG D.Pr sel mu) (Sall sel mu u) d d' (cAof sel mu cst)
              ((∏ P : rowSG D.Pr sel mu, qOf P.1) ^ cst.B)
def WideA : Prop :=
  ∀ (D : D7) (X : Fields) (s : Seam D X), s.Ok → X.Ok →
  ∀ (Pr : Primes X), Pr.Ok → X.IsCond Pr.cond →
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
  ∀ (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ), TaylorLogMetric.IsChi D χ → IsDgen D cD →
  ∀ (u : Pr.Word), Nat.Coprime (Ideal.absNorm cc) (Pr.T u) →
  ∀ (p : ℕ) [Fact p.Prime], p = Pr.T u →
  ∀ (w : HeightOneSpectrum (𝓞 X.K)) (ι : X.K →+* ℂ_[p]), JetSumTable.Induces ι w →
    ∃ uu : X.Tau → ℂ_[p], (∀ τ, ‖uu τ‖ = 1) ∧
      ∀ (a b : ℕ), Even a → Even b →
      ∀ (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E))), StandardKernelAtTorus.OffT SB D.host.q (Ideal.absNorm cc) (Pr.T u) →
        (∀ P, P ∈ Sall ↔ P ∈ Pr.vT u ∨ P ∈ SB) →
      ∀ (SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))) (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG'),
        JetSumTable.StdAtT d.1 → JetSumTable.StdAtT d'.1 →
      ∀ (cA cB' : ℕ), Nat.Coprime cA (Pr.T u) → Nat.Coprime cB' (Pr.T u) →
        ClauseA (ambOf s B χ cD) Pr u w ι uu SB Sall d d' cA cB'
end GlobalTheory.Proof.NarrowJetMoments


