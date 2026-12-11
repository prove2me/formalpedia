-- Prove2me | Definitions.hex_b6.hex_ba.Def_SQChunk074kh
-- name    : SQChunk074kh
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:18:38.152625+00:00
-- url     : https://prove2.me/theorems/b6bad15a-0ad1-5659-a581-cb654fbb6261
-- title:
--   SQChunk074kh
-- statement:
--   SQChunk074kh is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kg. It gives writing the reset network and its frozen-station controls across all branches. $$\mathrm{noncomputable\ section}$$ The controlled layout is constructed for every input branch. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kg (job 88a5b201 PUBLISHED run451); body verbatim from keeper 074kh (envelope audited: kh needs only kg-chain decls, kf/ke/kd/kc/ma/mb transitively via kg); maxHeartbeats absent.

import Definitions.hex_1f.hex_ca.Def_SQChunk074kg

set_option autoImplicit false

/-! # Writing the reset network and its frozen-station controls -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
  (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

def attachedWidth :=
  max (max (printWidth A D k n t) (headerWidth A D k n t)) (queryWidth A D T k n t slots)

def attachedCost (N : ℕ) :=
  queryCost A D T k n t slots N
    (printCost A D k n t N (headerCost A D k n t N +
      4 * Child.buildCost A.scheme.m A.scheme.d t D.scheme.d) +
      4 * ((whole A D).width + 2 * D.format.width))

/-- The dictionary contains at most three local tables, independent
of the state, host, group and old attachment labels. -/
theorem attached_net [Field F] {I : Type*} (x : I → (pair A k).obj)
    (qs : I → Attachment.Query T D slots 0) (z : I → (headers A D t).obj)
    (hloc : Local A D k n t ha hm x (fun i => ((qs i).fresh, (qs i).M.commands)))
    (hheader : HeaderLocal A D k n t ha x z)
    (hbuild : ∀ i, cast (congrArg (fun v => (Child.Graph v D.scheme.d).obj) hm.symm)
      (Child.build A.scheme.m A.scheme.d t D.scheme.d (A.nav (x i).1, z i)) = header D (qs i).fresh)
    (hquery : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ attachedWidth A D T k n t slots) ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → attachedWidth A D T k n t slots ≤ u →
      (∀ f ∈ gates, f ∈ L) → Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L (T.format.pair (pair A k)) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (attachedCost A D T k n t slots N) := by
  let y (i : I) : (whole A D).obj := ((qs i).fresh, (qs i).M.commands)
  obtain ⟨f, g, hf, hg, write⟩ := writer_net A D k n t ha hm x y z hloc hheader hbuild hr hn
  obtain ⟨e, he, run⟩ := query_net A D T k n t slots ha hm x qs hquery hr hn
  refine ⟨{f, g, e}, Finset.card_le_three, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> unfold attachedWidth <;> omega
  intro u N L hu hw hl access
  unfold attachedWidth at hw
  have h := write hu (by omega) (by omega) (hl f (by simp)) (hl g (by simp)) access
  have proj : Circuit F (whole A D) D.format Prod.fst ((whole A D).width + 2 * D.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have fresh := h.comp (Computes.of_map (y := fun i => (qs i).fresh) (Map.circuit hu proj)
    (fun _ => rfl))
  simp only [one_mul] at fresh
  exact run hu (by omega) (hl e (by simp)) access fresh

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.ResetRate -/

/-!
# Quantitative contract for one encoded contraction or reset

A phase reduces block height by exactly `r`. Its constants are
independent of the number of hosts and blocks. Only the charge on
long addresses can involve a polynomial of the global width `w`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

structure Budget where
  load : ℕ
  tag : ℕ
  reach : ℕ
  width : ℝ
  mass : ℝ

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F} {u : ℕ}

/-- Choose an artificially large full degree so noncore marks cannot
propagate. Only the small core graph needs to be stored. -/
def degreeBound (S : Setup F x y) (T : Template F) (Δ : ℕ) := Δ + 2 ^ S.h + 2 ^ T.scheme.m

structure Ready (Δ : ℕ) (P : Budget) (s : Snapshot.Data S T u) : Prop where
  live : Nonempty s.G.V
  neutral : s.Neutral
  tagged : s.Tagged P.tag
  bounded : s.G.Bounded Δ (degreeBound S T Δ) (P.load * S.z)
  tracks : S.first.Tracks s.G P.reach
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (S : Setup F x y) (T : Template F) (u Δ : ℕ) (P : Budget) :=
  Snapshot.restrict (Ready (S := S) (T := T) (u := u) Δ P)

namespace Phase

def base (S : Setup F x y) (r : ℕ) (P : Budget) :=
  100 + 2 ^ r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount + P.load + S.d

def rate (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  base S r P + 2 ^ T.scheme.e + Nat.clog 2 (1 + T.scheme.ℓ)

def short (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  rate S T r P + T.count + T.scheme.ℓ + P.tag

def after (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) (K : ℕ) (ρ C σ : ℝ) : Budget :=
  ⟨K * P.load, P.tag + (rate S T r P) ^ K, K * P.reach,
    ρ * P.width + C * (S.fringe.Z + σ), P.mass + 2 * P.width⟩

/-- Preconditions shared by all encoded inputs at a phase boundary. -/
structure Input (S : Setup F x y) (T : Template F) (P : Budget) (w r b u v d K : ℕ)
    (σ : ℝ) : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  vpos : 0 < v
  divides : S.z ∣ v
  units : u = b * v
  initial : u ∣ S.U
  ceiling : u ≤ S.U
  load : u ≤ P.load * S.z
  group : r ≤ T.scheme.h
  height : T.scheme.h ≤ S.h
  room : K ≤ 2 ^ r
  positive : 0 < K
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  names : S.e ≤ 3 * w
  lower : w ≤ T.scheme.m
  upper : T.scheme.m + K * (S.h + 1) ≤ 2 * w
  small : (short S T r P) ^ K ≤ w / 4
  origins : 3 * (K * P.reach) ≤ S.d
  reach : 0 < P.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ S.cap
  slack : K * (P.load * S.z : ℕ) * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (S : Setup F x y) (T : Template F) (P : Budget) (w r u v Δ Δ' d' K : ℕ)
    (ρ C σ : ℝ) where
  next : Template F
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ d'
  core : next.full = false
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ (base S r P) ^ K
  counters : next.count ≤ (base S r P) ^ K
  bits : next.scheme.ℓ ≤ (1 + P.tag) * (rate S T r P) ^ K
  labels : Finset (Table F)
  few : labels.card ≤ (short S T r P) ^ K
  small : ∀ k ∈ labels, Processor.arity k ≤ (short S T r P) ^ K
  scale : ℕ
  size : ℕ
  cost : size ≤ 2 ^ T.scheme.m * (100 + w + short S T r P) ^ K +
    2 ^ (T.scheme.m + T.scheme.h) * (short S T r P) ^ K
  transfer : Transforms F scale (Allowed F w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' (after S T r P K ρ C σ)) size

end Phase

def Phase (F : Type) [Field F] (Δ Δ' d d' b K : ℕ) (ρ C : ℝ) : Prop :=
  ∀ {x y : Wire} (S : Setup F x y) (T : Template F) (P : Budget)
    (w r u v : ℕ) (σ : ℝ), Phase.Input S T P w r b u v d K σ →
    Nonempty (Phase.Output S T P w r u v Δ Δ' d' K ρ C σ)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end


