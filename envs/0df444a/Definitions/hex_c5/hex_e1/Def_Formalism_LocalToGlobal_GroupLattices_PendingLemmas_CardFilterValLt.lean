-- Prove2me | Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:15:58.771682+00:00
-- url     : https://prove2.me/theorems/c5e13533-cb99-474f-aadf-9f0667944514
-- title:
--   Card Filter Val Lt
-- statement:
--   Definitions and structural lemmas for Card Filter Val Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Mat
variable {R : Type*} [CommRing R]
def catM {n : ℕ} (l : ℕ) (A : Matrix (Fin n) (Fin n) R) (x : Fin n → ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun a t => if t.val < n - l then A a t else x a (t.val - (n - l))
def mulC {n n' : ℕ} (B : Matrix (Fin n') (Fin n) R) (x : Fin n → ℕ → R) : Fin n' → ℕ → R :=
  fun a i => ∑ b, B a b * x b i
def lastMinor {n : ℕ} (l : ℕ) (hl : l ≤ n) (z : Fin n → ℕ → R) : R :=
  Matrix.det (Matrix.of fun r i : Fin l => z ⟨n - l + r.val, by have := r.isLt; omega⟩ i.val)
end Mat
section Block
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
end Block
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
def idxI : (j : ℕ) → YI X j →
    (Σ v : Fin (X.Fl.Pj j).nV, Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1)))
  | 0, x => ⟨x.1, (x.2.1, (Fin.cast (rankJ X 0).symm x.2.2.1, Fin.cast (rankJ X 0).symm x.2.2.2))⟩
  | j + 1, x => ⟨x.1, (x.2.1, (Fin.cast (rankJ X (j + 1)).symm x.2.2.1, Fin.cast (rankJ X (j + 1)).symm x.2.2.2))⟩
def yL (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) (X.Pj j).Xsp :=
  fun a t => MvPolynomial.X (idxI X j ⟨v, (s, (a, t))⟩)
def numB (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : DA X Kc j :=
  if IsOddPos s then (yMat X Kc j v s).det ^ (exY X j v s).toNat * (YtMat X Kc j v s).det ^ (exT X j v s).toNat
  else (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat
def denB (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : DA X Kc j :=
  if IsOddPos s then (yMat X Kc j v s).det ^ (-exY X j v s).toNat * (YtMat X Kc j v s).det ^ (-exT X j v s).toNat
  else 1
def hvOdd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    (X.Pj j).Xsp :=
  ∏ k, (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)).det
def xd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) :
    Fin (NN X.G.P.m X.t (j + 1)) → ℕ → DA X Kc j :=
  mulC (dMat X Kc j v s).transpose fun a i => algebraMap X.G.Kf (DA X Kc j) (x a i)
def hvOdd' (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    DA X Kc j :=
  ∏ k, (catM (h k) (yMat X Kc j v s) (xd X Kc j v s x)).det
end Hv
section Shape
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Shape
section Rule
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
def hvEven (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ NN X.G.P.m X.t j) : (X.Pj j).Xsp :=
  ∏ k, (Matrix.of fun i t : Fin (h k) => ∑ a, MvPolynomial.C (x a i.val) * yL X j v s a (Fin.castLE (hh k) t)).det
def hvEven' (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ NN X.G.P.m X.t j) : DA X Kc j :=
  ∏ k, (Matrix.of fun i t : Fin (h k) =>
    ∑ b, xd X Kc j v s x b i.val * yMat X Kc j v s b (Fin.castLE ((hh k).trans (NN_le X j)) t)).det
end Rule
section Minor
variable {R : Type*} [CommRing R]
end Minor
section OddBidet
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
end OddBidet
section Vt
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))
def VtG : Submodule X.G.Kf (MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf) :=
  Submodule.span X.G.Kf {Z | ∃ F : ∀ v : X.Pl, MvPolynomial (Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf,
    (∀ v, F v ∈ Vsp X.G.Kf (lam v)) ∧ Z = ∏ v, rename (fun x => (⟨v, x⟩ :
      Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) (F v)}
end Vt
section Deg
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (m₀ : ℕ) (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
def wG (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) → ℕ :=
  fun x => if (⟨x.1, x.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0
def wBk (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Σ v : Fin (X.Fl.Pj j).nV, Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) → ℕ :=
  fun x => if (⟨(idxJ X j x).1, (idxJ X j x).2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0
end Deg
end Formalism.L2.G.Pend


