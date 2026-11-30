-- Prove2me | solution 2 for WilliamsonShmoys.connected_planar_euler_face_certificate__p2m_b5c387cc_fe7e_4039_9011_ee95aed75dd4_a2
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-23T18:39:23.25601+00:00
-- url     : https://prove2.me/submissions/96effe92-aa94-432f-ac42-9ad59f4e6d3b


import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Theorems.hex_ae.hex_9a.Thm_WilliamsonShmoys_connected_drawing_face_count__p2m_044c324d_acb7_4615_b70a_8b8b8a044876_a2
-- Prove2me | Theorems.Thm_WilliamsonShmoys_connected_planar_euler_face_certificate__p2m_b5c387cc_fe7e_4039_9011_ee95aed75dd4_a2
-- name    : WilliamsonShmoys.connected_planar_euler_face_certificate__p2m_b5c387cc_fe7e_4039_9011_ee95aed75dd4_a2
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-11-01T11:57:22.183192+00:00
-- url     : https://prove2.me/theorems/034f5ef2-6768-4eb9-83c3-8c1c8d5ce02b
-- title:
--   Euler and face-incidence certificate for a connected planar drawing
-- statement:
--   For a finite connected simple graph with at least three vertices and the supplied crossing-free drawing, there is a natural face count satisfying Euler’s equation and the lower bound of three edge-side incidences per face.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).
open WilliamsonShmoys

theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : HasPlanarDrawingOn H)
    (hconn : H.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ f : ℕ,
      Fintype.card V + f = H.edgeFinset.card + 2 ∧
      3 * f ≤ 2 * H.edgeFinset.card := by
  first
    | exact _root_.WilliamsonShmoys.connected_drawing_face_count__p2m_044c324d_acb7_4615_b70a_8b8b8a044876_a2
    | (apply _root_.WilliamsonShmoys.connected_drawing_face_count__p2m_044c324d_acb7_4615_b70a_8b8b8a044876_a2 <;> assumption)
