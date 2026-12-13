-- Prove2me | Definitions.hex_f3.hex_87.Def_MOP_NonEvasiveUnion
-- name    : MOP_NonEvasiveUnion
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T23:04:03.467778+00:00
-- url     : https://prove2.me/theorems/f3871204-4a68-5d2c-89b9-4a34a5ebeef9
-- title:
--   Inductive definition of deletion, link, closed star, and non-evasiveness
-- statement:
--   Deletion, vertex link, and closed star of a face on a finite label set V are defined. Non-evasiveness is generated from the void complex on nonempty V, a one-point simplex, or a vertex whose deletion and link are both non-evasive. No fixed common vertex order is required.
-- source:
--   Jesus Aransay, Laureano Lamban, Julio Rubio, On the limitations of ROBDDs in deciding the evasiveness of Boolean functions, Discrete Mathematics Letters 16 (2025), 43-50, doi:10.47443/dml.2025.089, https://www.dmlett.com/archive/v16/DML25_v16_pp43-50.pdf . Definitions 2.3, 2.4, 2.6 and Remark 2.1. The active ground set is represented as a subset of Fin n and is reduced on both branches. Empty ground sets have no constructor. The closed star of a face uses Jeffs-Novik Section 2.1.

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion

noncomputable section

namespace MindUploadOpen.NonEvasiveUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift

def costar {n : ℕ} (K : Code n) (v : Fin n) : Code n :=
  {s | s ∈ K ∧ v ∉ s}

def vertexLink {n : ℕ} (K : Code n) (v : Fin n) : Code n :=
  {s | s ∈ K ∧ v ∉ s ∧ insert v s ∈ K}

def closedStar {n : ℕ} (K : Code n) (s : Finset (Fin n)) : Code n :=
  {t | t ∈ K ∧ t ∪ s ∈ K}

inductive NonEvasive {n : ℕ} : Finset (Fin n) → Code n → Prop
  | void (V : Finset (Fin n)) (hV : V.Nonempty) : NonEvasive V ∅
  | point (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V) :
      NonEvasive V ({∅, {v}} : Code n)
  | branch (V : Finset (Fin n)) (K : Code n) (v : Fin n)
      (hv : v ∈ V) (hK : IsSimplicial K) (hGround : ∀ s ∈ K, s ⊆ V)
      (hCostar : NonEvasive (V.erase v) (costar K v))
      (hLink : NonEvasive (V.erase v) (vertexLink K v)) :
      NonEvasive V K

end MindUploadOpen.NonEvasiveUnion


