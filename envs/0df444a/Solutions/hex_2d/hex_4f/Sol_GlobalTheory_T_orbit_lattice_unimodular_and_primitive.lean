-- Prove2me | solution 1 for GlobalTheory.T.orbit_lattice_unimodular_and_primitive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:57.704472+00:00
-- url     : https://prove2.me/submissions/a8a25ad6-7060-46e8-9ed3-2ba3a82df599

import Mathlib
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_28.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitiveStatement
import Theorems.hex_e1.hex_1d.Thm_GlobalTheory_RowsOrb_Basic_exists_smul_mem_lat
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_RowsOrb_Basic_hT_span_left
import Theorems.hex_46.hex_14.Thm_GlobalTheory_RowsOrb_Basic_hT_span_right
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_RowsOrb_Basic_latSpan_le
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_RowsOrb_Basic_mem_XO
import Theorems.hex_a0.hex_e5.Thm_GlobalTheory_RowsOrb_Basic_mem_hdual_iff
import Theorems.hex_ef.hex_09.Thm_GlobalTheory_RowsOrb_Basic_mem_orth_iff
import Theorems.hex_94.hex_df.Thm_GlobalTheory_RowsOrb_Basic_pW_coe
import Theorems.hex_a9.hex_ae.Thm_GlobalTheory_RowsOrb_Basic_pr_Wb
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_RowsOrb_Basic_pr_X
import Theorems.hex_da.hex_92.Thm_GlobalTheory_RowsOrb_hb_apply
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_RowsOrb_mem_Lmap
import Theorems.hex_72.hex_05.Thm_GlobalTheory_RowsOrb_mem_Wb
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_RowsOrb_zb_coe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_isLattice (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : Submodule.IsLattice D.host.E Λ) : Submodule.IsLattice D.host.E (Lmap X u Λ) := by
  refine ⟨?_, ?_⟩
  · have hfg : (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))).FG := hΛ.fg.map _
    haveI : Module.Finite (𝓞 D.host.E) (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) := Module.Finite.iff_fg.2 hfg
    haveI : IsNoetherian (𝓞 D.host.E) (Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    refine Submodule.FG.of_le_of_isNoetherian (T := Λ.map ((pW X).restrictScalars (𝓞 D.host.E))) ?_
    intro w hw
    rw [mem_Lmap] at hw
    obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hw
    refine ⟨l, hl, ?_⟩
    apply Subtype.ext
    change pr X l = (w : (VS D).V)
    have hx0 : pr X x = 0 := pr_X X ((mem_XO X u x).1 hx)
    calc pr X l = pr X (l + x) := by rw [map_add, hx0, add_zero]
      _ = pr X w := by rw [hlx]
      _ = w := pr_Wb X w.2
  · rw [eq_top_iff]
    intro w _
    obtain ⟨o, ho, hmem⟩ := exists_smul_mem_lat Λ hΛ (w : (VS D).V)
    have h1 : o • w ∈ Lmap X u Λ := by
      rw [mem_Lmap]
      exact Submodule.mem_sup_left hmem
    have ho' : ((o : D.host.E)) ≠ 0 := by simpa using ho
    have e : w = ((o : D.host.E)⁻¹) • (o • w) := by
      rw [← algebraMap_smul D.host.E o w, smul_smul]
      have : (o : D.host.E)⁻¹ * algebraMap (𝓞 D.host.E) D.host.E o = 1 := inv_mul_cancel₀ ho'
      rw [this, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_prim (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hF : FixedHyp D Λ (lf D (X.Fu u))) (t : D.host.E) :
    t • zb X u ∈ Lmap X u Λ ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  rw [mem_Lmap, Submodule.coe_smul, zb_coe, Submodule.mem_one]
  have hXsp : Xsp (lf D (X.Fu u)) = Submodule.span D.host.E (Set.range X.eX) := by
    show (X.Fu u).X = _
    rw [FlagG.X, X.Fu_e]
  have hz : (lf D (X.Fu u)).fl.z = X.zu u := X.flagZVector u
  constructor
  · intro h
    obtain ⟨l, hl, x, hx, hsum⟩ := Submodule.mem_sup.1 h
    have hxX := (mem_XO X u x).1 hx
    have hzo : t • X.zu u ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      rw [map_smul]
      rw [hT_span_left X.eX (X.zu u) (fun a => (X.zu_orth u a).1) hy, smul_zero]
    have hxo : x ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      exact hT_span_left X.eX x (fun a => hT_span_right X.eX (X.eX a) (fun b => X.ee a b) hxX) hy
    have hl' : l = t • X.zu u - x := by rw [← hsum, add_sub_cancel_right]
    have hlo : l ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [hl']; exact Submodule.sub_mem _ hzo hxo
    have hmem : t • (lf D (X.Fu u)).fl.z ∈ Lsub Λ (lf D (X.Fu u)) := by
      rw [hz]
      unfold Lsub Lrep
      rw [hXsp]
      refine Submodule.mem_inf.2 ⟨?_, hzo⟩
      rw [← hsum]
      exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hl, hlo⟩) hxX
    obtain ⟨o, ho⟩ := hF.2.2.2.2 t hmem
    exact ⟨o, ho⟩
  · rintro ⟨o, rfl⟩
    apply Submodule.mem_sup_left
    have hzΛ : X.zu u ∈ Λ := by
      have := hF.2.2.1.1
      rwa [hz] at this
    rw [algebraMap_smul]
    exact Λ.smul_mem o hzΛ
end GlobalTheory.RowsOrb.Basic
end
end
section
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section A
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end A
end Formalism.MainNotions.LatticeGluingRadicals
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7}
variable (X : HidaSetting D)
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
theorem lmap_unimod (Y : Full X) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ ∈ Y.what₂ u) :
    Formalism.HermitianLatticesTheory.IsUnimodular (hb X) (Lmap X u Λ) := by
  have hrow := (Y.rowsOK u).1 Λ hΛ
  have hU : Formalism.HermitianLatticesTheory.dual (VS D).hT Λ = Λ := hrow.2.1.2.1
  have memΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, (VS D).hT y x ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
    intro x
    rw [← mem_hdual_iff, hU]
  obtain ⟨f, L, hff, hef, hL, hz, hΛeq⟩ := Y.split u Λ hΛ
  simp only [X.Fu_e] at hef hL
  rw [X.Fu_e] at hΛeq
  unfold Formalism.HermitianLatticesTheory.IsUnimodular
  apply le_antisymm
  · intro w hw
    rw [mem_hdual_iff] at hw
    have hwW := (mem_Wb X _).1 w.2
    obtain ⟨w', hw'⟩ : ∃ w' : (VS D).V, w' = (w : (VS D).V) - ∑ a, (VS D).hT (f a) w • X.eX a := ⟨_, rfl⟩
    have hfe : ∀ a b, (VS D).hT (f b) (X.eX a) = if a = b then 1 else 0 := by
      intro a b
      rw [a_herm, hef]
      split_ifs <;> simp
    have hw'f : ∀ b, (VS D).hT (f b) w' = 0 := by
      intro b
      rw [hw']
      simp only [map_sub, map_sum, map_smul, hfe, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have hw'e : ∀ b, (VS D).hT (X.eX b) w' = 0 := by
      intro b
      rw [hw']
      simp only [map_sub, map_sum, map_smul, X.ee, (hwW b).1, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        sub_zero]
    have hw'Λ : w' ∈ Λ := by
      rw [memΛ]
      intro y hy
      rw [hΛeq] at hy
      obtain ⟨y1, hy1, y3, hy3, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨y0, hy0, l, hl, rfl⟩ := Submodule.mem_sup.1 hy1
      have h0 : (VS D).hT y0 w' = 0 := hT_span_left X.eX w' hw'e (latSpan_le (Formalism.L2.SG.Saturated.aaS D) X.eX hy0)
      have h3 : (VS D).hT y3 w' = 0 := hT_span_left f w' hw'f (latSpan_le (fun a => (Formalism.L2.SG.Saturated.aaS D a)⁻¹) f hy3)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h0, h3, zero_add, add_zero]
      have hle : ∀ a, (VS D).hT l (X.eX a) = 0 := by
        intro a; rw [a_herm, (hL l hl a).1, star_zero]
      have e1 : (VS D).hT l w' = (VS D).hT l w := by
        rw [hw']
        simp only [map_sub, map_sum, map_smul, hle, smul_zero, Finset.sum_const_zero, sub_zero]
      have hpl : pW X l ∈ Lmap X u Λ := by
        rw [mem_Lmap, pW_coe, pr_apply]
        have e0 : ∑ a, (VS D).hT (X.eX a) l • X.fY a = 0 := by
          simp only [(hL l hl _).1, zero_smul, Finset.sum_const_zero]
        rw [e0, sub_zero]
        refine Submodule.sub_mem_sup ?_ ?_
        · rw [hΛeq]
          exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
        · rw [mem_XO]
          exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have h2 := hw _ hpl
      rw [hb_apply, pW_coe, pr_apply] at h2
      have e2 : (VS D).hT (l - ∑ a, (VS D).hT (X.fY a) l • X.eX a - ∑ a, (VS D).hT (X.eX a) l • X.fY a) w =
          (VS D).hT l w := by
        simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.map_smulₛₗ, LinearMap.smul_apply, (hwW _).1, (hwW _).2, smul_zero, Finset.sum_const_zero,
          sub_zero]
      rw [e1, ← e2]
      exact h2
    show (w : (VS D).V) ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 D.host.E) (GlobalTheory.TypeAsm.F0 X u).X
    have e3 : (w : (VS D).V) = w' + ∑ a, (VS D).hT (f a) w • X.eX a := by rw [hw', sub_add_cancel]
    rw [e3]
    refine Submodule.add_mem_sup hw'Λ ?_
    rw [mem_XO]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro w hw
    rw [mem_hdual_iff]
    intro y hy
    rw [hb_apply]
    rw [mem_Lmap] at hw hy
    obtain ⟨l1, hl1, x1, hx1, h1⟩ := Submodule.mem_sup.1 hy
    obtain ⟨l2, hl2, x2, hx2, h2⟩ := Submodule.mem_sup.1 hw
    have hx1' := (mem_XO X u x1).1 hx1
    have hx2' := (mem_XO X u x2).1 hx2
    have hyW := (mem_Wb X _).1 y.2
    have hwW := (mem_Wb X _).1 w.2

    have ea : (VS D).hT x1 w = 0 := hT_span_left X.eX w (fun a => (hwW a).1) hx1'

    have eb : (VS D).hT (y : (VS D).V) x2 = 0 :=
      hT_span_right X.eX _ (fun a => by rw [a_herm, (hyW a).1, star_zero]) hx2'
    have ec : (VS D).hT x1 x2 = 0 :=
      hT_span_left X.eX x2 (fun a => hT_span_right X.eX (X.eX a) (fun b => X.ee a b) hx2') hx1'
    have ed : (VS D).hT l1 x2 = 0 := by
      have := eb; rw [← h1, map_add, LinearMap.add_apply, ec, add_zero] at this; exact this
    have key : (VS D).hT (y : (VS D).V) w = (VS D).hT l1 l2 := by
      rw [← h1, map_add, LinearMap.add_apply, ea, add_zero, ← h2, map_add, ed, add_zero]
    rw [key]
    exact (memΛ l2).1 hl2 l1 hl1
end GlobalTheory.RowsOrb.Basic
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.Basic
theorem lmap_basic : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word),
    GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Submodule.IsLattice D.host.E (GlobalTheory.RowsOrb.Lmap X u Λ) ∧
      Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) (GlobalTheory.RowsOrb.Lmap X u Λ) ∧
      ∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ GlobalTheory.RowsOrb.Lmap X u Λ ↔
        t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  intro D large₂ X Y u _ Λ hΛ
  have hF : FixedHyp D Λ (lf D (X.Fu u)) := ((Y.rowsOK u).1 Λ hΛ).2.1
  exact ⟨lmap_isLattice X u Λ hF.1, lmap_unimod X Y u Λ hΛ, lmap_prim X u Λ hF⟩
end GlobalTheory.RowsOrb.Basic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Submodule.IsLattice D.host.E (GlobalTheory.RowsOrb.Lmap X u Λ) ∧ Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) (GlobalTheory.RowsOrb.Lmap X u Λ) ∧ ∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ GlobalTheory.RowsOrb.Lmap X u Λ ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  first | exact @GlobalTheory.RowsOrb.Basic.lmap_basic | exact GlobalTheory.RowsOrb.Basic.lmap_basic | (intros; apply GlobalTheory.RowsOrb.Basic.lmap_basic <;> assumption)
