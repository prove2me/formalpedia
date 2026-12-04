-- Prove2me | Definitions.hex_dd.hex_20.Def_CatalanHashing_Dynamic_RebuildWindows
-- name    : CatalanHashing_Dynamic_RebuildWindows
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T10:33:15.901898+00:00
-- url     : https://prove2.me/theorems/dd203f9d-a49f-51ad-b06e-3762f5eba9f3
-- title:
--   Update-volume windows and physical scan costs for graveyard Catalan hashing
-- statement:
--   Fix an oblivious sequence and a positive integer threshold $T$. Count the whole item on insertion, the key on deletion, and zero on a query. The window index after a prefix of volume $U$ is $\lfloor U/T\rfloor$. An update that changes this quotient incorporates itself into a rebuild and starts a fresh window. The other operations are grouped by their common window index. The physical scan length comes directly from the mission dictionary's execution trace.
--
--   This conservative variant of the update counters in §8.1 accounts for all deletions. Within a window, ordinary updates introduce fewer than $T$ charged words, so their total dominates each of the paper’s two counters. A single update can cross several multiples and still uses one boundary operation. Only the residue modulo $T$ is needed to detect crossings online.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.3 (the update budget, Lemmas 8.1–8.3, and the scan part of Proposition 8.4). https://arxiv.org/html/2611.05235v1#S8

import Definitions.hex_b8.hex_bb.Def_CatalanHashing_Dynamic_Model

namespace CatalanHashing.Dynamic

/-- Words charged to the rebuild counter. Every deletion charges the key length. -/
def Op.rebuildWords {w : ℕ} : Op w → ℕ
  | .insert k v => itemLength k v
  | .delete k => k.val.length
  | .query _ => 0

/-- Total charged words in the first n operations of an oblivious trace. -/
def rebuildPrefix {w : ℕ} (σ : List (Op w)) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (σ[i]?.map Op.rebuildWords).getD 0

/-- A window is indexed by completed multiples of T charged words. An update
crossing several multiples still triggers only one rebuild. -/
def rebuildEpoch {w : ℕ} (T : ℕ) (σ : List (Op w)) (i : ℕ) : ℕ :=
  rebuildPrefix σ i / T

/-- Operations that do not cross a window boundary. -/
def ordinaryIndices {w : ℕ} (T : ℕ) (σ : List (Op w)) : Finset (Fin σ.length) :=
  Finset.univ.filter fun i => rebuildEpoch T σ i.val = rebuildEpoch T σ (i.val + 1)

/-- Ordinary operations belonging to window e. -/
def windowIndices {w : ℕ} (T : ℕ) (σ : List (Op w)) (e : ℕ) : Finset (Fin σ.length) :=
  (ordinaryIndices T σ).filter fun i => rebuildEpoch T σ i.val = e

/-- Physical scan length of the ith operation in a run. -/
noncomputable def Dictionary.scanAt {N w b : ℕ} (D : Dictionary N w b)
    (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) : ℕ :=
  (((D.run ω σ)[i.val]?).map Prod.snd).getD 0

end CatalanHashing.Dynamic


