-- Prove2me | solution 1 for GlobalTheory.T.card_row_automorphisms_eq_lattice_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:15:23.710808+00:00
-- url     : https://prove2.me/submissions/dff381a6-e936-46a1-a372-b14243bd9296

import Mathlib
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizerStatement
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_RowsOrb_mem_Lmap
import Theorems.hex_d9.hex_54.Thm_GlobalTheory_RowsOrbCard_conj_iota
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_RowsOrbCard_conj_isom
import Theorems.hex_8c.hex_dd.Thm_GlobalTheory_RowsOrbCard_conj_unconj
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_RowsOrbCard_definiteInclusion_orthogonal_negativeVector
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_RowsOrbCard_iota_apply
import Theorems.hex_20.hex_01.Thm_GlobalTheory_RowsOrbCard_iota_h
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RowsOrbCard_unconj_conj
import Theorems.hex_c7.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_X_le_perp
import Theorems.hex_3e.hex_c6.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_mem_Mof
import Theorems.hex_95.hex_e5.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_mk_eq_mk
import Theorems.hex_0a.hex_8e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_weight_formula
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
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end GlobalTheory.RowsOrbCard
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
theorem frF_Xa' (F : FlagG S r T) (hT : T ≠ 0) (k : ℕ) : (GlobalTheory.TypeAsm.frF F hT).Xa k = F.Xa k := by
  unfold Formalism.HermitianLatticeCounting.S6.FlagD.Xa FlagG.Xa
  have h : (fun b : Fin r => (GlobalTheory.TypeAsm.frF F hT).e b.castSucc) = F.e := funext fun b => GlobalTheory.TypeAsm.fv_cast F b
  rw [h]
end Gen
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
theorem frF_X' (F : FlagG S r T) (hT : T ≠ 0) : (GlobalTheory.TypeAsm.frF F hT).X = F.X := by
  unfold Formalism.HermitianLatticeCounting.S6.FlagD.X
  rw [frF_Xa']
  unfold FlagG.Xa FlagG.X
  congr 1
  ext x; simp
end Gen
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem fixedFrameOfWord_X : (GlobalTheory.TypeAsm.F0 X u).X = (X.Fu u).X := frF_X' _ _
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem iota_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V) (w : Wb X) :
    iota X u w ∈ PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ ↔ w ∈ Lmap X u Λ := by
  rw [PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mem_Mof, mem_Lmap, fixedFrameOfWord_X]
  constructor
  · rintro ⟨a, haΛ, hmk⟩
    rw [iota_apply, PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mk_eq_mk] at hmk
    refine Submodule.mem_sup.2 ⟨a, haΛ, (w : (VS D).V) - a, ?_, by abel⟩
    have := Submodule.neg_mem _ hmk
    rw [neg_sub] at this
    exact this
  · intro hw
    obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hw
    have hxX : x ∈ (X.Fu u).X := hx
    have hlp : l ∈ perpS (VS D) (X.Fu u).X := by
      have : l = (w : (VS D).V) - x := by rw [← hlx]; abel
      rw [this]
      exact Submodule.sub_mem _ (Wb_le X u w) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.X_le_perp D (X.Fu u) hxX)
    refine ⟨⟨l, hlp⟩, hl, ?_⟩
    rw [iota_apply, PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.mk_eq_mk]
    have : l - (w : (VS D).V) = -x := by rw [← hlx]; abel
    show l - (w : (VS D).V) ∈ _
    rw [this]
    exact Submodule.neg_mem _ hxX
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem gmap_conj (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : Wb X ≃ₗ[D.host.E] Wb X) :
    Formalism.HermitianLatticesTheory.gmap (conj X u g) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) =
              PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ ↔
      Formalism.HermitianLatticesTheory.gmap g (Lmap X u Λ) = Lmap X u Λ := by
  have key : ∀ w, iota X u w ∈ Formalism.HermitianLatticesTheory.gmap (conj X u g) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) ↔
      w ∈ Formalism.HermitianLatticesTheory.gmap g (Lmap X u Λ) := by
    intro w
    simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨(iota X u).symm y, (iota_mem X u Λ _).1 (by simpa using hy), ?_⟩
      apply (iota X u).injective
      rw [← h, ← conj_iota]
      simp
    · rintro ⟨y, hy, h⟩
      refine ⟨iota X u y, (iota_mem X u Λ y).2 hy, ?_⟩
      rw [conj_iota, h]
  constructor
  · intro h
    ext w
    rw [← key, h, iota_mem]
  · intro h
    ext q
    rw [← (iota X u).apply_symm_apply q, key, h, iota_mem]
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem conj_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : MulAction.stabilizer (Gz X u) (Lmap X u Λ)) :
    conj X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) ∈
      PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ) := by
  have hz : (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u) = zb X u :=
    MulAction.mem_stabilizer_iff.1 (g : Gz X u).2
  have hL : Formalism.HermitianLatticesTheory.gmap (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (Lmap X u Λ) =
      Lmap X u Λ := MulAction.mem_stabilizer_iff.1 g.2
  have hg : ∀ x y, hb X ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) x)
      ((((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) y) = hb X x y :=
    ((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)).2
  refine ⟨⟨conj_isom X u _ hg, ?_⟩, (gmap_conj X u Λ _).2 hL⟩
  have e := conj_iota X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X) (zb X u)
  rw [hz, definiteInclusion_orthogonal_negativeVector] at e
  exact e
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem unconj_mem (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (σ : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ)) :
    ∃ (h1 : unconj X u σ.1 ∈ Formalism.HermitianLatticesTheory.isom (hb X)) (h2 : (⟨unconj X u σ.1, h1⟩ : Formalism.HermitianLatticesTheory.isom (hb X)) ∈ Gz X u),
      (⟨⟨unconj X u σ.1, h1⟩, h2⟩ : Gz X u) ∈ MulAction.stabilizer (Gz X u) (Lmap X u Λ) := by
  obtain ⟨⟨hi, hz⟩, hM⟩ := σ.2
  have h1 : unconj X u σ.1 ∈ Formalism.HermitianLatticesTheory.isom (hb X) := by
    intro x y
    rw [← iota_h, ← iota_h]
    have e : ∀ w, iota X u (unconj X u σ.1 w) = σ.1 (iota X u w) := fun w => by simp [unconj]
    rw [e, e]
    exact hi _ _
  refine ⟨h1, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff]
    show unconj X u σ.1 (zb X u) = zb X u
    apply (iota X u).injective
    simp only [unconj, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, definiteInclusion_orthogonal_negativeVector]
    exact hz
  · rw [MulAction.mem_stabilizer_iff]
    show Formalism.HermitianLatticesTheory.gmap (unconj X u σ.1) (Lmap X u Λ) = Lmap X u Λ
    rw [← gmap_conj, conj_unconj]
    exact hM
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem card_stab (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Nat.card (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.stabZ (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb D (X.Fu u))
        (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.zbar D (X.Fu u)) (PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.Mof D (X.Fu u) Λ)) =
      Nat.card (MulAction.stabilizer (Gz X u) (Lmap X u Λ)) := by
  refine (Nat.card_congr
    { toFun := fun g => ⟨conj X u (((g : Gz X u) : Formalism.HermitianLatticesTheory.isom (hb X)) : Wb X ≃ₗ[D.host.E] Wb X), conj_mem X u Λ g⟩
      invFun := fun σ => ⟨⟨⟨unconj X u σ.1, (unconj_mem X u Λ σ).1⟩, (unconj_mem X u Λ σ).2.1⟩,
        (unconj_mem X u Λ σ).2.2⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact unconj_conj X u _
      right_inv := fun σ => by
        apply Subtype.ext
        exact conj_unconj X u _ }).symm
end GlobalTheory.RowsOrbCard
end
end
section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb
theorem card_autLz : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ →
    ∀ Λ ∈ Y.what₂ u, Nat.card (autLz D (X.Fu u) Λ) =
      Nat.card (MulAction.stabilizer (GlobalTheory.RowsOrb.Gz X u) (GlobalTheory.RowsOrb.Lmap X u Λ)) := by
  intro D large₂ X Y u _ Λ hΛ
  rw [PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.row_weight_formula D u (X.Fu u) Λ ((Y.rowsOK u).1 Λ hΛ)]
  exact GlobalTheory.RowsOrbCard.card_stab X u Λ
end GlobalTheory.RowsOrb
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
theorem solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ ∈ Y.what₂ u, Nat.card (autLz D (X.Fu u) Λ) = Nat.card (MulAction.stabilizer (GlobalTheory.RowsOrb.Gz X u) (GlobalTheory.RowsOrb.Lmap X u Λ)) := by
  first | exact @GlobalTheory.RowsOrb.card_autLz | exact GlobalTheory.RowsOrb.card_autLz | (intros; apply GlobalTheory.RowsOrb.card_autLz <;> assumption)
