-- Prove2me | solution 1 for GlobalTheory.HL.CoordTerm.isTermW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:12.775412+00:00
-- url     : https://prove2.me/submissions/9da5ae9a-9579-4195-99b2-972eecce41f6

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLatticesStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLatticesStatement
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Theorems.hex_7a.hex_59.Thm_GlobalTheory_HL_CoordTerm_grp_e
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_HL_CoordTerm_lat_inj
import Theorems.hex_6f.hex_82.Thm_GlobalTheory_HL_CoordTerm_lat_img
import Theorems.hex_fc.hex_39.Thm_GlobalTheory_HL_CoordTerm_inTh_iff
import Theorems.hex_48.hex_f5.Thm_GlobalTheory_HL_CoordTerm_mkW_surj
import Theorems.hex_a0.hex_99.Thm_GlobalTheory_HL_CoordTerm_mem_inn
import Theorems.hex_ac.hex_aa.Thm_GlobalTheory_HL_CoordTerm_trace_smul
import Theorems.hex_2d.hex_1d.Thm_GlobalTheory_HL_CoordTerm_mem_graphOf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_19.hex_84.Thm_GlobalTheory_HL_CoordInnerSnd_mem_inn
import Theorems.hex_84.hex_40.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_surj
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_ab.hex_fa.Thm_GlobalTheory_T_framePairCoordinates_transport_innerLattices
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_T_hermitianFrameCoordinates_transport_innerLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordTerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
namespace GlobalTheory.HL.CoordTerm
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), ∀ (S : Frames M.L r k) (c : Coord P S), ∀ (d : LocNG.Datum P) (n n' : V ≃ₗ[E] V) (Λ : Submodule M.L.O V), LocNG.IsTermOver P d ⟨Λ, fun b => n (P.A.f b), fun b => n' (P.B.f b), P.A.T, P.B.T⟩ ∧ n ∈ P.A.N ∧ n' ∈ P.B.N ∧ Λ = LocNG.img n (P.A.LamStd d.L) ∧ Λ = LocNG.img n' (P.B.LamStd d.L') ↔ S.IsTermW (c.dat d) (c.lat Λ) (c.grp n) (c.grp n') := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P S c d n n' Λ
  letI := hM.loc
  haveI := hM.char0
  obtain ⟨hth, hN, hN', -⟩ := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c
  obtain ⟨-, iA, -, sA⟩ := GlobalTheory.T.hermitianFrameCoordinates_transport_innerLattices M hM H r k P S c
  obtain ⟨-, iB, -, sB⟩ := GlobalTheory.T.framePairCoordinates_transport_innerLattices M hM H r k P S c
  have hA := (iA d.L).1 d.hL
  have hB := (iB d.L').1 d.hL'
  have eA : Λ = LocNG.img n (P.A.LamStd d.L) ↔
      c.lat Λ = c.grp n • S.stdLat S.f S.es (c.inn P.A.f d.L) := by
    rw [← sA, ← lat_img, lat_inj]
  have eB : Λ = LocNG.img n' (P.B.LamStd d.L') ↔
      c.lat Λ = c.grp n' • S.stdLat S.f' S.es' (c.inn P.B.f d.L') := by
    rw [← sB, ← lat_img, lat_inj]
  have ed : ∀ b, c.grp n' (S.f' b) - c.grp n (S.f b) = c.e (n' (P.B.f b) - n (P.A.f b)) := by
    intro b; rw [c.f_eq, c.f'_eq, grp_e, grp_e, map_sub]
  have key : n ∈ P.A.N → n' ∈ P.B.N → Λ = LocNG.img n (P.A.LamStd d.L) →
      Λ = LocNG.img n' (P.B.LamStd d.L') →
      ((∀ g, M.split = some g →
        H.Admissible g (⟨Λ, fun b => n (P.A.f b), fun b => n' (P.B.f b), P.A.T, P.B.T⟩ : Term V M r) ∧
        H.iotaGraph g ⟨Λ, P.A.f, P.B.f, P.A.T, P.B.T⟩ = d.io) ↔
      ((∀ b, S.InTh (c.lat Λ) (c.grp n' (S.f' b) - c.grp n (S.f b))) ∧
        (c.dat d).2.2 = S.graphOf (c.lat Λ))) := by
    intro hn hn' h1 h2
    rw [hN] at hn
    rw [hN'] at hn'
    rw [eA] at h1
    rw [eB] at h2
    cases hs : M.split with
    | none =>
      have h0 : S.th = 1 := by rw [← hth, LocNG.theta, hs]
      have hI : ∀ x, S.InTh (c.lat Λ) x ↔ x ∈ c.lat Λ := by
        intro x; simp [Frames.InTh, h0]
      obtain ⟨-, a2, a3⟩ := GlobalTheory.HL.StdLat.stdLat_spec M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) _ hA
      obtain ⟨-, b2, b3⟩ := GlobalTheory.HL.StdLat.stdLat_spec M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) _ hB
      refine iff_of_true (by simp) ⟨fun b => ?_, ?_⟩
      · rw [hI]
        refine Submodule.sub_mem _ ?_ ?_
        · rw [h2]
          exact Submodule.smul_mem_pointwise_smul _ _ _
            ((b2 (r + 1) le_rfl _).2 (Submodule.subset_span ⟨b, b.2, rfl⟩)).1
        · rw [h1]
          exact Submodule.smul_mem_pointwise_smul _ _ _
            ((a2 (r + 1) le_rfl _).2 (Submodule.subset_span ⟨b, b.2, rfl⟩)).1
      · have tA := fun x => (a3 x).trans (trace_smul hn.2 _ x).symm
        have tB := fun x => (b3 x).trans (trace_smul hn'.2 _ x).symm
        rw [← h1] at tA
        rw [← h2] at tB
        ext p
        constructor
        · rintro ⟨x', x, rfl, ⟨-, u', u⟩ | u⟩
          · obtain ⟨y, y1, y2, y3⟩ := (tA _).1 ((mem_inn c _ _ _).2 ⟨x, rfl, u⟩)
            obtain ⟨z, z1, z2, z3⟩ := (tB _).1 ((mem_inn c _ _ _).2 ⟨x', rfl, u'⟩)
            exact ⟨z, z1, y, y1, z2, y2, z3, y3, (hI _).2 (Submodule.sub_mem _ z1 y1)⟩
          · rw [d.io_L hs] at u; exact u.elim
        · rintro ⟨z, z1, y, y1, z2, y2, z3, y3, -⟩
          obtain ⟨x, e, u⟩ := (mem_inn c _ _ _).1 ((tA _).2 ⟨y, y1, y2, y3⟩)
          obtain ⟨x', e', u'⟩ := (mem_inn c _ _ _).1 ((tB _).2 ⟨z, z1, z2, z3⟩)
          exact ⟨x', x, Prod.ext e' e, Or.inl ⟨hs, u', u⟩⟩
    | some g =>
      have hq : S.th = (g.q : F) := by rw [← hth, LocNG.theta, hs]
      have hd : ∀ p, p ∈ (c.dat d).2.2 ↔ ∃ (x' : ↥(H.perp (H.X P.B.f))) (x : ↥(H.perp (H.X P.A.f))),
          p = (c.e x', c.e x) ∧ (H.mkW P.B.f x', H.mkW P.A.f x) ∈ d.io := by
        intro p; simp [Coord.dat, hs]
      simp only [Option.some.injEq, forall_eq']
      refine and_congr ?_ ?_
      · refine forall_congr' fun b => ?_
        rw [ed, inTh_iff, hq]
      · constructor
        · intro h
          ext p
          rw [hd, mem_graphOf c hM g hs Λ P.A.T P.B.T, h]
        · intro h
          ext ⟨w', w⟩
          obtain ⟨x', rfl⟩ := mkW_surj P.B.f w'
          obtain ⟨x, rfl⟩ := mkW_surj P.A.f w
          have hh : (c.e x', c.e x) ∈ (c.dat d).2.2 ↔ (c.e x', c.e x) ∈ S.graphOf (c.lat Λ) := by rw [h]
          rw [hd, mem_graphOf c hM g hs Λ P.A.T P.B.T] at hh
          have inj : ∀ (Z : Set (H.Wb P.B.f × H.Wb P.A.f)),
              (∃ (y' : ↥(H.perp (H.X P.B.f))) (y : ↥(H.perp (H.X P.A.f))),
                (c.e x', c.e x) = (c.e y', c.e y) ∧ (H.mkW P.B.f y', H.mkW P.A.f y) ∈ Z) ↔
              (H.mkW P.B.f x', H.mkW P.A.f x) ∈ Z := by
            intro Z
            constructor
            · rintro ⟨y', y, e, u⟩
              have e1 : x' = y' := Subtype.ext (c.e.injective (congrArg Prod.fst e))
              have e2 : x = y := Subtype.ext (c.e.injective (congrArg Prod.snd e))
              rw [e1, e2]; exact u
            · intro u; exact ⟨x', x, rfl, u⟩
          exact ((inj _).symm.trans (hh.symm.trans (inj _)))
  constructor
  · rintro ⟨⟨-, -, -, -, hG⟩, hn, hn', h1, h2⟩
    obtain ⟨k1, k2⟩ := (key hn hn' h1 h2).1 hG
    exact ⟨hA, hB, (hN n).1 hn, (hN' n').1 hn', eA.1 h1, eB.1 h2, k1, k2⟩
  · rintro ⟨-, -, hn, hn', h1, h2, k1, k2⟩
    have hn := (hN n).2 hn
    have hn' := (hN' n').2 hn'
    have h1 := eA.2 h1
    have h2 := eB.2 h2
    exact ⟨⟨rfl, rfl, ⟨n, hn, rfl, h1⟩, ⟨n', hn', rfl, h2⟩, (key hn hn' h1 h2).2 ⟨k1, k2⟩⟩, hn, hn', h1, h2⟩
end GlobalTheory.HL.CoordTerm
