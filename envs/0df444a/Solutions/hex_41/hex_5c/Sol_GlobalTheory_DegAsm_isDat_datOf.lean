-- Prove2me | solution 1 for GlobalTheory.DegAsm.isDat_datOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:55:36.404568+00:00
-- url     : https://prove2.me/submissions/6b7ac5b9-289a-42f4-ab62-2b94c25e30d3

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBound
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_bc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTermStatement
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpace
import Theorems.hex_2b.hex_89.Thm_GlobalTheory_DegAsm_DatEmb_exists_equiv
import Theorems.hex_41.hex_3c.Thm_GlobalTheory_DegAsm_DatEmb_isDat_pre
import Theorems.hex_69.hex_6f.Thm_GlobalTheory_DegAsm_DatEmb_mem_sup_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_DegAsm_AdaptInv_sameGr_symm
import Theorems.hex_38.hex_32.Thm_GlobalTheory_DegAsm_adapt_invariants
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_DegCnt_FixIdx_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_DegCnt_InnerIndex_main
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_DegCnt_NFGeom_II_le_uPerp
import Theorems.hex_dd.hex_a7.Thm_GlobalTheory_DegCnt_NFGeom_II_le_wSp
import Theorems.hex_23.hex_b8.Thm_GlobalTheory_DegCnt_NF_geometry
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_DegCnt_PrimPerp_main
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_DegCnt_SplitIdx_main
import Theorems.hex_f4.hex_bc.Thm_GlobalTheory_DegCnt_ToLift_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_c2.hex_a2.Thm_GlobalTheory_T_definiteLift_embedded_datum_of_term
import Theorems.hex_67.hex_01.Thm_P2M_GlobalTheory_DegCnt_NFGeom_mem_perp__b010c7cdb5ee
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegAsm.DatEmb
open GlobalTheory.Mass
section Lin
variable {K V W C : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup C] [Module K C]
end Lin
variable {K W C : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup W] [Module K W]
  [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [AddCommGroup C] [Module K C]
  [Module (𝓞 K) C] [IsScalarTower (𝓞 K) K C]
end GlobalTheory.DegAsm.DatEmb
namespace GlobalTheory.DegAsm
open DatEmb GlobalTheory.Mass Formalism.HermitianLatticeCounting.P
private theorem span_gs_Iio_le_orthogonal {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    {H : HermSpace K V} {r : ℕ} (F : FlagD H r) (n : ℕ) {v : V}
    (hv : ∀ a : Fin (r + 1), H.B (F.e a) v = 0) {x : V} (hx : x ∈ F.Xa n) : H.B x v = 0 := by
  unfold FlagD.Xa at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, -, rfl⟩ := hy
    exact hv _
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]
private theorem flag_e_mem_V0 {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    {H : HermSpace K V} {r : ℕ} (F F' : FlagD H r) (a : Fin (r + 1)) : F.e a ∈ V0 F F' := by
  induction a using Fin.lastCases with
  | last => exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
  | cast b => exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨b, b.2, rfl⟩))
end GlobalTheory.DegAsm
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
open DatEmb GlobalTheory.Mass Formalism.HermitianLatticeCounting.P
namespace GlobalTheory.DegAsm
theorem _root_.solution : ∀ (K V W : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (H : HermSpace K V) (HW : HermSpace K W) (e : W →ₗ[K] V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (F G : FlagD H r) (𝔡 : Ideal (𝓞 K)) (N : NF H r) (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → IsEmb F HW e → Adapt F G 𝔡 N → N.IsTerm g Λ → IsDat HW g (lat0 F e Λ) r (N.gI g Λ) (datOf F G e g Λ) ∧ 1 ≤ N.gI g Λ ∧ (N.gI g Λ : ℝ) ≤ N.Del ∧ GlobalTheory.Mass.PD HW.B.flip ∧ Module.finrank K W + 2 * r + 1 = Module.finrank K V := by
  intro K V W _ _ _ _ _ _ _ _ _ _ _ _ _ H HW e hK r F G 𝔡 N g Λ hg hE hA hT
  obtain ⟨-, hX, -, -, -, -, -, -, hlat⟩ := adapt_invariants K V H hK r F G 𝔡 N hA
  obtain ⟨-, -, -, -, hL0', hio⟩ := hlat g Λ
  have hSG : SameGr F N.F := hA.2.1
  have hSG' : SameGr N.F F := AdaptInv.sameGr_symm hSG
  obtain ⟨hfull, ⟨hW1, hW2, hW3⟩, -, hrank, hWn, huP, hwSp, hwSp', -, -, -, -⟩ :=
    NF.geometry K V H hK r N
  obtain ⟨-, -, -, -, -, hFX, -, hlF, -⟩ := hfull
  obtain ⟨H', hH', hH'PD, -, -, -, hDat⟩ := GlobalTheory.T.definiteLift_embedded_datum_of_term K V H hK r N g Λ hg hT
  obtain ⟨-, hgI, hiI, -, hle, -⟩ := GlobalTheory.DegCnt.FixIdx.main K V H hK r N g Λ hg hT
  have frame : ∀ v : V, (∀ a, H.B (F.e a) v = 0) ↔ (∀ a, H.B (N.F.e a) v = 0) := by
    intro v
    constructor
    · intro hv a
      have hd := span_gs_Iio_le_orthogonal F a.val hv (hSG a)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hd
      rw [hd]
      exact hv a
    · intro hv a
      have hd := span_gs_Iio_le_orthogonal N.F a.val hv (hSG' a)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hd
      rw [hd]
      exact hv a
  have hEm : ∀ v : V, (∀ a, H.B (N.F.e a) v = 0) ↔ v ∈ LinearMap.range e ⊔ N.F.X := by
    intro v
    rw [← frame, hX]
    exact hE.2 v
  have hiso : ∀ x y, H.B (e x) (e y) = HW.B x y := hE.1
  have hfr : ∀ y, ∀ a, H.B (N.F.e a) (e y) = 0 := fun y =>
    (hEm _).2 (Submodule.mem_sup_left (LinearMap.mem_range_self e y))
  have hXV : N.F.X ≤ V0 N.F N.F' := le_sup_left.trans le_sup_left
  have hXII : ∀ x, x ∈ N.F.X → x ∈ wSp N.F N.F' → x ∈ II N.F N.F' := fun x hx hw =>
    (hFX x hx).1 ((NFGeom.mem_perp' _ x).1 hw)
  have hWw : ∀ y : N.Wt, (y : V) ∈ wSp N.F N.F' := fun y => by
    rw [hwSp]
    exact Submodule.mem_sup_left y.2
  have hWu : ∀ y : N.Wt, (y : V) ∈ uPerp N.F N.F' := fun y => by
    rw [huP, hWn]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left y.2)
  have huS : uPerp N.F' N.F = uPerp N.F N.F' := by
    unfold uPerp
    rw [sup_comm]
  have hIIL : ∀ x, x ∈ II N.F N.F' → x ∈ flagPairDefinitePartLattice N.F N.F' Λ ∧ x ∈ flagPairDefinitePartLattice N.F' N.F Λ := by
    intro x hx
    refine ⟨⟨⟨NFGeom.II_le_uPerp N hx, Submodule.mem_sup_right hx.1⟩, NFGeom.II_le_wSp N hx⟩,
      ⟨⟨?_, Submodule.mem_sup_right hx.2⟩, ?_⟩⟩
    · show x ∈ uPerp N.F' N.F
      rw [huS]
      exact NFGeom.II_le_uPerp N hx
    · show x ∈ wSp N.F' N.F
      rw [hwSp']
      exact NFGeom.II_le_wSp N hx
  have he : ∀ w, e w ∈ N.F.X → w = 0 := by
    intro w hw
    apply HW.nondeg
    intro y
    rw [← hiso]
    exact span_gs_Iio_le_orthogonal N.F r (hfr y) hw
  have hc : ∀ y : N.Wt, (y : V) ∈ N.F.X → y = 0 := by
    intro y hy
    have h0 : (y : V) ∈ N.Wt ⊓ II N.F N.F' :=
      Submodule.mem_inf.2 ⟨y.2, (hFX _ hy).1 (fun w hw => hW1 _ y.2 _ hw)⟩
    rw [hW2] at h0
    exact Subtype.ext ((Submodule.mem_bot K).1 h0)
  have h1 : ∀ w, ∃ y : N.Wt, e w - N.Wt.subtype y ∈ N.F.X := by
    intro w
    obtain ⟨x, hx, hxo⟩ := hlF (e w) (hfr w)
    obtain ⟨y, hy, i, hi, hyi⟩ := Submodule.mem_sup.1 (hW3 _ hxo)
    refine ⟨⟨y, hy⟩, ?_⟩
    have hd : e w - y = x + i := by
      calc e w - y = (e w - x) - y + x := by abel
        _ = (y + i) - y + x := by rw [hyi]
        _ = x + i := by abel
    simp only [Submodule.subtype_apply]
    rw [hd]
    exact add_mem hx (Submodule.mem_inf.1 hi).1
  have h2 : ∀ y : N.Wt, ∃ w, e w - N.Wt.subtype y ∈ N.F.X := by
    intro y
    have hf : ∀ a, H.B (N.F.e a) y = 0 := fun a => hW1 _ y.2 _ (flag_e_mem_V0 N.F N.F' a)
    obtain ⟨v, hv, x, hx, hvx⟩ := Submodule.mem_sup.1 ((hEm y).1 hf)
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
    refine ⟨w, ?_⟩
    simp only [Submodule.subtype_apply]
    rw [← hvx]
    simpa using N.F.X.neg_mem hx
  obtain ⟨φ, hφX⟩ := DatEmb.exists_equiv N.F.X e N.Wt.subtype he hc h1 h2
  simp only [Submodule.subtype_apply] at hφX
  have hφ : ∀ x y, H'.B (φ x) (φ y) = HW.B x y := by
    intro x y
    rw [hH', ← hiso]
    have e1 : H.B (e x - φ x) (e y) = 0 := span_gs_Iio_le_orthogonal N.F r (hfr y) (hφX x)
    have e2 : H.B (φ x : V) (e y - φ y) = 0 := by
      rw [← H.herm, hW1 _ (φ x).2 _ (hXV (hφX y)), star_zero]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e1
    rw [map_sub, sub_eq_zero] at e2
    rw [e1, e2]
  have hP := DatEmb.isDat_pre φ hφ N.j_le hDat
  have hlat0 : lat0 F e Λ = lat0 N.F e Λ := by
    unfold lat0
    rw [hX]
  have hdat : datOf F G e g Λ = datOf N.F N.F' e g Λ := by
    unfold datOf
    rw [hX, hL0', hio]
  have q1 : lat0 N.F e Λ = DatEmb.pre φ (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) := by
    ext w
    simp only [lat0, DatEmb.pre, GlobalTheory.Mass.latIn, Submodule.mem_comap, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
    have hsub : e w - (φ w : V) ∈ Λ ⊔ rs (𝓞 K) N.F.X := Submodule.mem_sup_right (hφX w)
    show _ ↔ (φ w : V) ∈ (rs (𝓞 K) (uPerp N.F N.F') ⊓ (Λ ⊔ rs (𝓞 K) N.F.X)) ⊓ rs (𝓞 K) (wSp N.F N.F')
    simp only [Submodule.mem_inf]
    constructor
    · intro h
      refine ⟨⟨hWu (φ w), ?_⟩, hWw (φ w)⟩
      simpa using Submodule.sub_mem _ h hsub
    · intro h
      simpa using Submodule.add_mem _ h.1.2 hsub
  have hS1 : flagPairDefinitePartLattice N.F' N.F Λ ≤ rs (𝓞 K) (wSp N.F N.F') := by
    rw [← hwSp']
    exact inf_le_right
  have hS2 : flagPairDefinitePartLattice N.F N.F' Λ ≤ rs (𝓞 K) (wSp N.F N.F') := inf_le_right
  have q2 : datOf N.F N.F' e g Λ = (DatEmb.pre φ (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F' N.F Λ)),
      ((iotaGraph N.F N.F' Λ (g : 𝓞 K)).comap ((N.Wt.subtype.prodMap N.Wt.subtype).restrictScalars (𝓞 K))).comap
        (((φ : W →ₗ[K] N.Wt).prodMap (φ : W →ₗ[K] N.Wt)).restrictScalars (𝓞 K))) := by
    refine Prod.ext ?_ ?_
    · ext w
      simp only [datOf, DatEmb.pre, GlobalTheory.Mass.latIn, Submodule.mem_comap, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply]
      refine DatEmb.mem_sup_iff hS1 ?_ (hWw (φ w)) (hφX w)
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      exact (hIIL x (hXII x hx1 hx2)).2
    · ext p
      simp only [datOf, Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.prodMap_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply]
      refine DatEmb.mem_sup_iff (S := (rs (𝓞 K) (wSp N.F N.F')).prod (rs (𝓞 K) (wSp N.F N.F')))
        (inf_le_left.trans (Submodule.prod_mono hS1 hS2)) ?_
        (Submodule.mem_prod.2 ⟨hWw (φ p.1), hWw (φ p.2)⟩)
        (Submodule.mem_prod.2 ⟨by simpa using hφX p.1, by simpa using hφX p.2⟩)
      intro q hq
      obtain ⟨hq1, hq2⟩ := Submodule.mem_inf.1 hq
      obtain ⟨ha1, ha2⟩ := Submodule.mem_prod.1 hq1
      obtain ⟨hb1, hb2⟩ := Submodule.mem_prod.1 hq2
      have i1 := hXII _ ha1 hb1
      have i2 := hXII _ ha2 hb2
      refine Submodule.mem_inf.2 ⟨Submodule.mem_prod.2 ⟨(hIIL _ i1).2, (hIIL _ i2).1⟩, ?_⟩
      exact Submodule.mem_sup_right (Submodule.mem_prod.2 ⟨i1.2, i2.1⟩)
  rw [hlat0, hdat, q1, q2]
  refine ⟨hP, hgI, ?_, ?_, ?_⟩
  · have h1' : (1 : ℝ) ≤ N.iI g Λ := by exact_mod_cast hiI
    have h0 : (0 : ℝ) ≤ N.gI g Λ := Nat.cast_nonneg _
    nlinarith
  · intro τ x hx
    have hpos := hH'PD τ (φ x) ((LinearEquiv.map_ne_zero_iff φ).2 hx)
    simpa [LinearMap.flip_apply, hφ] using hpos
  · rw [φ.finrank_eq]
    exact hrank
end GlobalTheory.DegAsm
