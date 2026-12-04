-- Prove2me | Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:04:30.470602+00:00
-- url     : https://prove2.me/theorems/d33ef31d-161f-5e11-8b19-d5adf45911e1
-- title:
--   Totally Positive Trace Ge Of Norm Discr
-- statement:
--   Definitions and structural lemmas for Totally Positive Trace Ge Of Norm Discr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipTwoThree
section RatTrans
open Module
open scoped InnerProductSpace Matrix
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
end RatTrans
section Arith
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]
end Arith
section LemT
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end LemT
section LemT2
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end LemT2
section LemTi
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
end LemTi
section LemTiP
open Module NumberField Formalism.BasicNotions
end LemTiP
section Rec
open Module NumberField Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Rec
section ColAbs
open Module NumberField Formalism.BasicNotions IsDedekindDomain
def IntSpanAtG {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] {n : ℕ} (w : Pl.Pl)
    (lam : Tau → DomWeight n) : AddSubgroup (MvPolynomial (Tau × Fin n × Fin n) LL) :=
  AddSubgroup.closure {p | ∃ (r : LL) (f : Tau → MvPolynomial (Fin n × Fin n) ℤ),
    r ∈ intW Pl w ∧ (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
    p = r • ten (fun τ => MvPolynomial.map (Int.castRingHom LL) (f τ))}
def LocBasisG {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) {n : ℕ} (w : Pl.Pl)
    (Q : HLat LL) (e : Q.ι ≃ Fin n) (γ : Matrix (Fin n) (Fin n) LL) : Prop :=
  IsUnit γ.det ∧ locW Pl w Q.L =
    Submodule.span (intW Pl w) (Set.range fun a : Fin n => ∑ i, γ i a • Q.b (e.symm i))
structure ColValG {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL)
    (Tau : Type) [Fintype Tau] {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (n q : ℕ)
    (C : Type) [Fintype C] (Lc : C → Submodule (𝓞 E) S.V) (lam : Tau → DomWeight n) (A : HLat LL) where
  ne : Nonempty C
  rho : Tau → (E →+* LL)
  Q : C → Tau → HLat LL
  Q_good : ∀ c τ, (Q c τ).Good
  eQ : ∀ c τ, (Q c τ).ι ≃ Fin n
  bc : ∀ c τ, S.V →+ (Q c τ).V
  bc_smul : ∀ c τ (a : E) y, bc c τ (a • y) = rho τ a • bc c τ y
  bc_L : ∀ c τ, (Q c τ).L = Submodule.span (𝓞 LL) (bc c τ '' (Lc c : Set S.V))
  bc_norm : ∀ c τ (v : InfinitePlace LL) y,
    (Formalism.HermitianLatticesTheory.majAt (Q c τ).b (Q c τ).X v (bc c τ y) (bc c τ y)).re =
      (v.embedding (rho τ (S.hT y y))).re
  latT : ∀ c, LatT S q (Lc c)
  co : A.V →ₗ[LL] (C → MvPolynomial (Tau × Fin n × Fin n) LL)
  co_inj : Function.Injective co
  co_range : ∀ F, (∃ x, co x = F) ↔ ∀ c, F c ∈ TSpan LL lam
  fin : ∀ (w : Pl.Pl) (γ : C → Tau → Matrix (Fin n) (Fin n) LL),
    (∀ c τ, LocBasisG Pl w (Q c τ) (eQ c τ) (γ c τ)) →
    ∀ x, x ∈ locW Pl w A.L ↔ ∀ c, actAll lam (fun τ => (γ c τ)⁻¹) (co x c) ∈ IntSpanAtG Pl w lam
  inf : ∀ (v : InfinitePlace LL) x,
    (Formalism.HermitianLatticesTheory.majAt A.b A.X v x x).re =
      ∑ c, (nfAll lam
        (actAll lam (fun τ => Matrix.reindex (eQ c τ) (eQ c τ) ((Q c τ).X v)⁻¹)
          (MvPolynomial.map v.embedding (co x c)))
        (actAll lam (fun τ => Matrix.reindex (eQ c τ) (eQ c τ) ((Q c τ).X v)⁻¹)
          (MvPolynomial.map v.embedding (co x c)))).re
structure ColHyp {LL : Type} [Field LL] [NumberField LL] (Pl : Rows.Places LL)
    {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (f n T : ℕ)
    {C : Type} (Lc : C → Submodule (𝓞 E) S.V) : Prop where
  tc : IsTotallyComplex LL

  tcE : IsTotallyComplex E
  pl : ∃ plEq : Pl.Pl ≃ HeightOneSpectrum (𝓞 LL),
    ∀ w (x : LL), x ≠ 0 → Pl.val w x = ((vAdd (plEq w) x : ℤ) : WithTop ℤ)
  deg : finrank ℚ E = 2 * f
  rank : S.rank = n
  npos : 0 < n
  Tpos : 0 < T
  conj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a)
  pos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ)
  lat : ∀ c, Submodule.IsLattice E (Lc c)
def ColSlopeAbs : Prop :=
  ∀ (LL : Type) [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL)
    (Tau : Type) [Fintype Tau] (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (f n T : ℕ)
    (C : Type) [Fintype C] (Lc : C → Submodule (𝓞 E) S.V) (lam : Tau → DomWeight n) (A : HLat LL),
    ColHyp Pl S f n T Lc → ColValG Pl Tau S n (T ^ (2 * f)) C Lc lam A →
    ∃ μs : Tau → ℝ, (∀ τ, MuStd (lam τ).natW (μs τ)) ∧
      A.mu = -(∑ τ, (∑ i, ((lam τ).w i : ℝ)) / n * Real.log T) + ∑ τ, μs τ
def SlopeMaxAbs : Prop :=
  ∀ (LL : Type) [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL)
    (Tau : Type) [Fintype Tau] (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (f n T : ℕ)
    (C : Type) [Fintype C] (Lc : C → Submodule (𝓞 E) S.V) (lam : Tau → DomWeight n) (A : HLat LL),
    ColHyp Pl S f n T Lc → ColValG Pl Tau S n (T ^ (2 * f)) C Lc lam A →
    (∀ c, ∃ y : Fin n → S.V, (∀ a, y a ∈ dualSub S (Lc c)) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) / (2 * f) ≤
        (n : ℝ) ^ 2 * (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2) →
    A.muMax ≤ ∑ τ, ((∑ i, ((lam τ).natW i : ℝ)) *
        Real.log (4 * (n : ℝ) ^ 4 * (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) / 2) ^ 2) +
      Real.log (cNu (lam τ).natW) - ((lam τ).detShift : ℝ) * Real.log T)
end ColAbs
section Polar
open Module NumberField Formalism.BasicNotions IsDedekindDomain
end Polar
section F7
open Module NumberField Formalism.BasicNotions IsDedekindDomain
end F7
section ColRec
open Module NumberField Formalism.BasicNotions IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ColVal.toG {D : D7} {u : D.what₂.Word} (h : ColVal D u) :
    ColValG D.what₂.places D.what₂.Tau (D.sp.X 0) (D.R.N 0) (Tu D u ^ (2 * D.R.f)) ((D.mem u).C.cls 0)
      (D.clsLat u 0) ((D.fm u).lam 0) ((D.fm u).lat 0) where
  ne := h.ne
  rho := h.rho
  Q := h.Q
  Q_good := h.Q_good
  eQ := h.eQ
  bc := h.bc
  bc_smul := h.bc_smul
  bc_L := h.bc_L
  bc_norm := h.bc_norm
  latT := h.latT
  co := h.co
  co_inj := h.co_inj
  co_range := h.co_range
  fin := h.fin
  inf := h.inf
end ColRec
section Fin23
open Formalism.BasicNotions
end Fin23
end Formalism.MainNotions.flipTwoThree


