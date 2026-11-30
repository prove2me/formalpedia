-- Prove2me | Definitions.hex_2b.hex_cf.Def_MarkovScatteringCharged_GraphMomentumRouting
-- name    : MarkovScatteringCharged_GraphMomentumRouting
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:54.254637+00:00
-- url     : https://prove2.me/theorems/2bcfe997-0e6b-5855-9311-0b2c1cf5e78f
-- title:
--   Shared-site coefficient context · GraphMomentumRouting
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentumRouting.lean

import Definitions.hex_95.hex_80.Def_MarkovScatteringCharged_GraphMomentum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel

/-! Exact elimination of the tree momenta. Each tree is given by a root and
successive leaf attachments. Every extra edge contributes a free variable.
The routing rule also works over an infinite abelian momentum group. -/

namespace MarkovScattering.GraphMomentum
noncomputable section

/-- A labelled rooted tree with n edges and n+1 vertices. Attaching a leaf
gives it the new label zero and shifts the old labels up by one. -/
inductive RoutingTree : ℕ → Type where
  | root : RoutingTree 0
  | attach {n} (T : RoutingTree n) (parent : Fin (n+1)) : RoutingTree (n+1)

namespace RoutingTree
variable {K : Type*} [AddCommGroup K] {n : ℕ}

def source : {k : ℕ} → RoutingTree k → Fin k → Fin (k+1)
  | _, .root => Fin.elim0
  | _, .attach T p => Fin.cons p.succ (fun i => (T.source i).succ)

def target : {k : ℕ} → RoutingTree k → Fin k → Fin (k+1)
  | _, .root => Fin.elim0
  | _, .attach T _ => Fin.cons 0 (fun i => (T.target i).succ)

/-- Subtract the outflow and add the inflow at every vertex. -/
def divergence : {k : ℕ} → RoutingTree k → (Fin k → K) → Fin (k+1) → K
  | _, .root, _ => 0
  | _, .attach T p, q => Fin.cons (q 0)
      (fun v => T.divergence (Fin.tail q) v - if v=p then q 0 else 0)

/-- The new leaf fixes its incident momentum. Move that injection to its
parent and recurse on the smaller tree. -/
def route : {k : ℕ} → RoutingTree k → (Fin (k+1) → K) → Fin k → K
  | _, .root, _ => Fin.elim0
  | _, .attach T p, x => Fin.cons (x 0)
      (T.route (fun v => x v.succ + if v=p then x 0 else 0))

theorem divergence_conserves (T : RoutingTree n) (q : Fin n → K) :
    ∑ v, T.divergence q v = 0 := by
  induction T with
  | root => simp [divergence]
  | attach T p ih =>
    rw [Fin.sum_univ_succ]
    simp [divergence,Finset.sum_sub_distrib,ih]

theorem route_divergence (T : RoutingTree n) (q : Fin n → K) :
    T.route (T.divergence q) = q := by
  induction T with
  | root => exact Subsingleton.elim _ _
  | attach T p ih =>
    simp [route,divergence,ih]

theorem divergence_route (T : RoutingTree n) (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    T.divergence (T.route x) = x := by
  induction T with
  | root =>
    ext v
    fin_cases v
    simpa [divergence] using hx.symm
  | attach T p ih =>
    rw [Fin.sum_univ_succ] at hx
    have hy : ∑ v, (x v.succ + if v=p then x 0 else 0) = 0 := by
      simpa [Finset.sum_add_distrib,add_comm] using hx
    have h := ih _ hy
    ext v
    cases v using Fin.cases with
    | zero => simp [route,divergence]
    | succ v =>
      simp [route,divergence,h]

/-- The recursive tree divergence equals the ordinary oriented graph incidence. -/
theorem divergence_eq_incidence (T : RoutingTree n) (q : Fin n → K) :
    T.divergence q = ∑ i, incidence (T.source i) (T.target i) (q i) := by
  induction T with
  | root => simp [divergence]
  | attach T p ih =>
    rw [Fin.sum_univ_succ]
    ext v
    cases v using Fin.cases with
    | zero => simp [divergence,source,target,incidence,Finset.sum_apply]
    | succ v =>
      simp [divergence,source,target,incidence,Finset.sum_apply,ih,Fin.tail,eq_comm]
      abel

/-- Conservation is a bijection between tree-edge momenta and balanced injections. -/
def balancedEquiv (T : RoutingTree n) :
    (Fin n → K) ≃ {x : Fin (n+1) → K // ∑ v, x v = 0} where
  toFun q := ⟨T.divergence q,T.divergence_conserves q⟩
  invFun x := T.route x.1
  left_inv := T.route_divergence
  right_inv x := Subtype.ext (T.divergence_route x.1 x.2)

/-- Eliminating constraints is valid for any joint weight, including local
numerators that depend on momenta on several incident edges. -/
theorem eliminate [Fintype K] [DecidableEq K] {R : Type*} [Fintype R]
    (T : RoutingTree n) (extra : R → Fin (n+1) → K) (W : (Fin n → K) → R → ℂ)
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) (he : ∀ r, ∑ v, extra r v = 0) :
    (∑ r, ∑ q, if T.divergence q + extra r = x then W q r else 0) =
      ∑ r, W (T.route (x-extra r)) r := by
  apply Finset.sum_congr rfl
  intro r _
  have hbal : ∑ v, (x-extra r) v = 0 := by simp [Finset.sum_sub_distrib,hx,he r]
  have iff_route (q : Fin n → K) : T.divergence q + extra r = x ↔ q = T.route (x-extra r) := by
    rw [← eq_sub_iff_add_eq]
    constructor
    · intro h
      rw [← h,T.route_divergence]
    · rintro rfl
      exact T.divergence_route _ hbal
  simp [iff_route]

end RoutingTree

variable {E F H B : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
  [Fintype H] [AddCommGroup B] [DecidableEq B]

theorem reindex_flowSum (e : E ≃ F) (d : F → H → B) (w : F → H → ℂ) (x : B) :
    flowSum (fun i => d (e i)) (fun i => w (e i)) x = flowSum d w x := by
  classical
  unfold flowSum
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl H))
  intro q
  have hs := e.sum_comp (fun j => d j (q (e.symm j)))
  have hp := e.prod_comp (fun j => w j (q (e.symm j)))
  simp only [Equiv.symm_apply_apply] at hs hp
  simp only [hs,hp,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply]

/-- Any labelling of the edges gives the same observed answer. -/
def labelledReadout [Fintype B] (d : E → H → B) (w : E → H → ℂ) (x : B) : ℂ :=
  readout (fun i => d ((Fintype.equivFin E).symm i)) (fun i => w ((Fintype.equivFin E).symm i)) x

theorem labelledReadout_eq [Fintype B] (d : E → H → B) (w : E → H → ℂ) (x : B) :
    labelledReadout d w x = flowSum d w x := by
  rw [labelledReadout,readout_eq_flowSum,reindex_flowSum]

end
end MarkovScattering.GraphMomentum


