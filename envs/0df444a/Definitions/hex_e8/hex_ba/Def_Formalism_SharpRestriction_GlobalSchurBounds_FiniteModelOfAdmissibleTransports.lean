-- Prove2me | Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:12:40.79293+00:00
-- url     : https://prove2.me/theorems/e8bae6c5-2dce-4768-8605-28eff9e50c36
-- title:
--   Finite Model Of Admissible Transports
-- statement:
--   Definitions and structural lemmas for Finite Model Of Admissible Transports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
namespace Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
abbrev Val (i : ℕ) : Type := (D.mem u).C.Y i → ℂ
def fnl {k M : Type} [Field k] [AddCommGroup M] [Module k M] {r : ℕ} (e : M ≃ₗ[k] (Fin r → k)) :
    (Fin r → k) ≃ₗ[k] Module.Dual k M := (dotProductEquiv k (Fin r)).trans e.dualMap
structure Unf (i : ℕ) (v : (D.mem u).A.vT) where
  Lc : Type
  [LcFin : Fintype Lc]

  nL : Lc → ℕ
  nL_pos : ∀ Λ, 0 < nL Λ

  ipL : Lc → (Val D u i →ₗ⋆[ℂ] Val D u i →ₗ[ℂ] ℂ)

  cf : Lc → (Fin (D.R.N i) → (D.mem u).A.Fv v) → (D.mem u).C.cls i

  tf : Lc → (Fin (D.R.N i) → (D.mem u).A.Fv v) → (Val D u i ≃ₗ[ℂ] Val D u i)

  cx : Lc → (Fin (D.R.N i) → (D.mem u).A.Fv v) → (D.mem u).C.cls i

  tx : Lc → (Fin (D.R.N i) → (D.mem u).A.Fv v) → (Val D u i ≃ₗ[ℂ] Val D u i)
  cf_surj : ∀ c, ∃ Λ f, f ≠ 0 ∧ cf Λ f = c
  cx_surj : ∀ c, ∃ Λ x, x ≠ 0 ∧ cx Λ x = c

  up_tie : ∀ Λ f, f ≠ 0 →
    ∃ e : (D.fm u).lv i v (cf Λ f) ≃ₗ[(D.mem u).A.Fv v] (Fin (D.R.N i) → (D.mem u).A.Fv v),
      (D.fm u).fv i v (cf Λ f) = fnl e f ∧
      ∀ φ ∈ (D.fm u).Fi i, ∀ x, (D.fm u).fv i v (cf Λ f) x = 1 →
        tf Λ f ((D.fm u).upT i v (cf Λ f) x (φ ((D.fm u).up i v (cf Λ f) x))) = tx Λ (e x) (φ (cx Λ (e x)))

  dn_tie : ∀ Λ x, x ≠ 0 →
    ∃ e : (D.fm u).lk i v (cx Λ x) ≃ₗ[(D.mem u).A.Fv v] (Fin (D.R.N i) → (D.mem u).A.Fv v),
      e ((D.fm u).te i v (cx Λ x)) = x ∧
      ∀ φ ∈ (D.fm u).Fi i, ∀ f, f ≠ 0 →
        tx Λ x ((D.fm u).dnT i v (cx Λ x) (fnl e f) (φ ((D.fm u).dn i v (cx Λ x) (fnl e f)))) = tf Λ f (φ (cf Λ f))

  dil_f : ∀ Λ f, f ≠ 0 → ∀ a : ((D.mem u).A.Fv v)ˣ, ∀ φ ∈ (D.fm u).Fi i,
    tf Λ f ((D.fm u).dilT i v a (cf Λ f) (φ ((D.fm u).dil i v a (cf Λ f)))) =
      tf Λ ((a : (D.mem u).A.Fv v) • f) (φ (cf Λ ((a : (D.mem u).A.Fv v) • f)))

  unfoldDilationUnit : ∀ Λ x, x ≠ 0 → ∀ a : ((D.mem u).A.Fv v)ˣ, ∀ φ ∈ (D.fm u).Fi i,
    tx Λ x ((D.fm u).dilT i v a (cx Λ x) (φ ((D.fm u).dil i v a (cx Λ x)))) =
      tx Λ (((a⁻¹ : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v) • x)
        (φ (cx Λ (((a⁻¹ : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v) • x)))

  ip_f : ∀ φ ∈ (D.fm u).Fi i, ∀ ψ ∈ (D.fm u).Fi i, (D.fm u).ipC i φ ψ =
    ∑ Λ, ((nL Λ : ℂ))⁻¹ * ∑ f ∈ Finset.univ.filter (fun f => f ≠ 0),
      ipL Λ (tf Λ f (φ (cf Λ f))) (tf Λ f (ψ (cf Λ f)))

  unfoldInnerProduct : ∀ φ ∈ (D.fm u).Fi i, ∀ ψ ∈ (D.fm u).Fi i, (D.fm u).ipC i φ ψ =
    ∑ Λ, ((nL Λ : ℂ))⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => x ≠ 0),
      ipL Λ (tx Λ x (φ (cx Λ x))) (tx Λ x (ψ (cx Λ x)))
attribute [instance] Unf.LcFin
variable {D u}
namespace Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
def P (Λ : H.Lc) (f : Fin (D.R.N i) → (D.mem u).A.Fv v) : Fn D u i →ₗ[ℂ] Val D u i :=
  (H.tf Λ f).toLinearMap ∘ₗ LinearMap.proj (H.cf Λ f)
def Q (Λ : H.Lc) (x : Fin (D.R.N i) → (D.mem u).A.Fv v) : Fn D u i →ₗ[ℂ] Val D u i :=
  (H.tx Λ x).toLinearMap ∘ₗ LinearMap.proj (H.cx Λ x)
end Unf
namespace Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
end Unf
namespace Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
include H
section ram
variable {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (hN : Nm D u i v φ = 0)
include hφ hN
end ram
end Unf
variable (D u)
def FiSt : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ (D.fm u).Fi i,
    Uop D u i v φ ∈ (D.fm u).Fi i ∧ Dop D u i v φ ∈ (D.fm u).Fi i ∧ ∀ a, dia D u i v a φ ∈ (D.fm u).Fi i
def CrossDia : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v v', v ≠ v' → ∀ φ ∈ (D.fm u).Fi i, ∀ a,
    dia D u i v' a (Uop D u i v φ) = Uop D u i v (dia D u i v' a φ) ∧
    dia D u i v' a (Dop D u i v φ) = Dop D u i v (dia D u i v' a φ) ∧
    ∀ b, dia D u i v' a (dia D u i v b φ) = dia D u i v b (dia D u i v' a φ)
def UnfAll : Prop := ∀ i, i ≤ D.R.m → ∀ v, Nonempty (Unf D u i v)
variable {D u}
section T7
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
end T7
variable (D u)
def UComm : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v v', v ≠ v' → ∀ φ ∈ (D.fm u).Fi i,
    Uop D u i v (Uop D u i v' φ) = Uop D u i v' (Uop D u i v φ)
def IntAtT : Prop :=
  ∀ i, i ≤ D.R.m → ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v,
    Into D u w (Uop D u i v) ((D.fm u).Bw i w v) ((D.fm u).S i w) ∧
    Into D u w (Dop D u i v) ((D.fm u).S i w) ((D.fm u).Bw i w v)
def IntOffT : Prop :=
  ∀ i, i ≤ D.R.m → ∀ w, ¬ OverT D u w → ∀ v,
    Into D u w (Uop D u i v) ((D.fm u).S i w) ((D.fm u).S i w) ∧ Into D u w (Dop D u i v) ((D.fm u).S i w) ((D.fm u).S i w)
def Rat0 : Prop :=
  ∀ v, (∀ x, ∃ y, (D.fm u).emb 0 y = Uop D u 0 v ((D.fm u).emb 0 x)) ∧
    ∀ x, ∃ y, (D.fm u).emb 0 y = Dop D u 0 v ((D.fm u).emb 0 x)
variable {D u}
variable (D u)
def KDia : Prop :=
  ∀ i, i < D.R.m → ∀ v a, ∀ φ ∈ (D.fm u).Fi i, KT D u i (dia D u i v a φ) = dia D u (i + 1) v a (KT D u i φ)
def KFi : Prop := ∀ i, i < D.R.m → ∀ φ ∈ (D.fm u).Fi i, KT D u i φ ∈ (D.fm u).Fi (i + 1)
variable {D u}
variable (D u)
structure FreeT where
  X : Type
  [XFin : Fintype X]
  [act : MulAction (∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ) X]
  free : ∀ (g : ∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ) (x : X), g • x = x → g = 1
  Θ : (D.mem u).A.Mu0 ≃ₗ[ℂ] (X → ℂ)
  equiv : ∀ v a (φ : (D.mem u).A.Mu0) (h : (D.mem u).A.rhoT v a φ ∈ (D.mem u).A.Mu0) x,
    Θ ⟨(D.mem u).A.rhoT v a φ, h⟩ x = Θ φ ((Pi.mulSingle v a : ∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ) • x)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
lemma rho_mem (v a) (φ : (D.mem u).A.Mu0) : (D.mem u).A.rhoT v a φ ∈ (D.mem u).A.Mu0 :=
  (D.mem u).A.Mu0_stable v a (Submodule.mem_map_of_mem φ.2)
lemma NmA_mem (v) (φ : (D.mem u).A.Mu0) : (D.mem u).A.Nm v φ ∈ (D.mem u).A.Mu0 := by
  unfold ColumnsAtT.Nm; rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun a _ => rho_mem v a φ)
def sT (R : Ranks) : ℕ := (R.t + 1) / 2
def Ul (D : D7) (u : D.what₂.Word) (i : ℕ) (l : List (D.mem u).A.vT) : Fn D u i →ₗ[ℂ] Fn D u i :=
  l.foldr (fun v g => (Uop D u i v).comp g) LinearMap.id
def chL (D : D7) (u : D.what₂.Word) : (j : ℕ) → (Fn D u 0 →ₗ[ℂ] Fn D u j)
  | 0 => LinearMap.id
  | j + 1 => (KT D u j).comp (chL D u j)
def chUK (D : D7) (u : D.what₂.Word) (l : List (D.mem u).A.vT) : (j : ℕ) → (Fn D u 0 →ₗ[ℂ] Fn D u j)
  | 0 => LinearMap.id
  | j + 1 => ((Ul D u (j + 1) l).comp (KT D u j)).comp (chUK D u l j)
def Ex : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, n => Ex j (n + 1) + (n + 1)
variable (D u) in

def LatticeChainWithoutLast (C : ℝ) : Prop :=
  ∀ w, OverT D u w →
    (∀ i, i < D.R.m →
      ((D.fm u).seenP w = false →
        Into D u w (fun φ => tpow D u (lossK D u C) • KT D u i φ) ((D.fm u).S i w) ((D.fm u).S (i + 1) w)) ∧
      ((D.fm u).seenP w = true → ∃ BV, IsBfam D u (i + 1) w BV ∧
        Into D u w (fun φ => tpow D u (lossK D u C) • KT D u i φ) ((D.fm u).S i w) (BV Finset.univ))) ∧
    (∀ i, i ≤ D.R.m → (D.fm u).seenP w = true → ∀ v, (D.fm u).tauOf w v ∉ tops D →
      Into D u w (fun φ => tpow D u (2 * Wt D u ((D.fm u).tauOf w v) + D.R.t) • φ) ((D.fm u).Bw i w v) ((D.fm u).S i w))
def UR (hR : Rat0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) : Vl D u 0 →ₗ[Ow D w] Vl D u 0 :=
  (descend ((D.fm u).emb 0) ((D.fm u).emb 0) ((D.fm u).emb_inj 0) (Uop D u 0 v) (hR v).1).restrictScalars (Ow D w)
def DR (hR : Rat0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) : Vl D u 0 →ₗ[Ow D w] Vl D u 0 :=
  (descend ((D.fm u).emb 0) ((D.fm u).emb 0) ((D.fm u).emb_inj 0) (Dop D u 0 v) (hR v).2).restrictScalars (Ow D w)
variable (D u)
def SlopeLine : Prop :=
  (D.fm u).ramLat.mu = ((D.fm u).lat 0).mu -
    (D.R.f : ℝ) * Real.log (((D.mem u).A.T : ℝ) - 1) / (((D.mem u).A.T : ℝ) - 2)
def LemB : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v,
    (0 ≤ ((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift →
      (D.fm u).S 0 w ≤ (D.fm u).Bw 0 w v ∧
      (∃ n : ℕ, len D u w ((D.fm u).Bw 0 w v) ((D.fm u).S 0 w) = n ∧
        (n : ℚ) = (D.what₂.places.ramIdx w : ℚ) *
          ((D.duS u : ℚ) * (wsum ((D.fm u).lam 0 ((D.fm u).tauOf w v)) : ℚ) / (D.R.k : ℚ)))) ∧
    (0 ≤ (D.fm u).bTop ((D.fm u).tauOf w v) →
      tL D u w ((D.fm u).bTop ((D.fm u).tauOf w v)) ((D.fm u).S 0 w) ≤ (D.fm u).Bw 0 w v ∧
      (∃ n : ℕ, len D u w ((D.fm u).Bw 0 w v) (tL D u w ((D.fm u).bTop ((D.fm u).tauOf w v)) ((D.fm u).S 0 w)) = n ∧
        (n : ℚ) = (D.what₂.places.ramIdx w : ℚ) * ((D.duS u : ℚ) *
          ((wsum ((D.fm u).lam 0 ((D.fm u).tauOf w v)) : ℚ) + (D.R.k : ℚ) * ((D.fm u).bTop ((D.fm u).tauOf w v) : ℚ)) /
            (D.R.k : ℚ))))
variable {D u}
def nb (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) : ℕ :=
  ((D.fm u).bTop ((D.fm u).tauOf w v)).toNat
def gR (hR : Rat0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) : Vl D u 0 →ₗ[Ow D w] Vl D u 0 :=
  (((D.mem u).A.T : ℕ) : Ow D w) ^ nb D u w v • UR hR w v
def GR (hR : Rat0 D u) (w : D.what₂.places.Pl) (l : List (D.mem u).A.vT) : Vl D u 0 →ₗ[Ow D w] Vl D u 0 :=
  l.foldr (fun v G => (gR hR w v).comp G) LinearMap.id
variable (D u) in

def DiaFi : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ (D.fm u).Fi i, ∀ a, dia D u i v a φ ∈ (D.fm u).Fi i
section Shift
open Formalism.MainNotions.PrimeDegreeVariant
end Shift
variable (D u) in

def ClassMapInjectiveBijectiveNorms : Prop :=
  Function.Injective (D.fm u).til ∧
  (∀ c, Function.Bijective ((D.fm u).stabMap c)) ∧
  (∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC) ∧
  (∀ (h : (D.fm u).PRat) (v : InfinitePlace D.what₂.LL) (x : Vl D u D.R.m),
      (Formalism.HermitianLatticesTheory.majAt (D.fm u).ptLat.b (D.fm u).ptLat.X v ((D.fm u).PtL h x) ((D.fm u).PtL h x)).re ≤
        ptB D u * (Formalism.HermitianLatticesTheory.majAt ((D.fm u).lat D.R.m).b ((D.fm u).lat D.R.m).X v x x).re)
variable (D u) in

def Rest (C : ℝ) : Prop :=
  DiaFi D u ∧ CrossDia D u ∧ UnfAll D u ∧ UComm D u ∧ IntAtT D u ∧ IntOffT D u ∧
  Nonempty (FreeT D u) ∧ SlopeLine D u ∧ LemB D u ∧
  LatticeChainWithoutLast D u C ∧ LevelChainUOperatorCommutation D u ∧ KDia D u ∧ ClassMapInjectiveBijectiveNorms D u ∧ Conclusion5Sharp D u
def RestF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word),
    HidaSetting (Fm.D x i) u → Rest (Fm.D x i) u C
end Formalism.MainNotions.product_first_zeroth_parts


