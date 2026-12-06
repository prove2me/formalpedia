-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.exists_mtTie_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:33.405213+00:00
-- url     : https://prove2.me/submissions/0055af63-e751-4ec3-bd2a-c8f8d980baca

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_40.hex_ab.Thm_GlobalTheory_Mem_LiftForms_exists_coord_tie
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_LiftForms_mtTie_of_clauses
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem solution {s : ℕ} (R : RealDat D A Ks) (F : Face D A) (X0 : BaseLevelRowSide D) (hC : R.Char F) (hOk : A.fam.Ok s)
    (hZ : R.LRatZ F) (hS : R.LStable F) (Y : RowsTie R F X0) :
    ∃ eMt, MtTie D A F.P0 F.ψ0 (R.toCx F).zs Y.tup eMt ∧ ∀ (i : Fin D.R.m) (t : T),
      (∀ x, Y.eV i t (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (eMt i t x)) =
        R.jV i t (lvlForm (A.fam.L i t).S (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ x)) ∧
      (∀ y, D.what₂.eMt (Y.tup t) ((i : ℕ) + 1) ((D.what₂.Zj (Y.tup t) ((i : ℕ) + 1)).starProjection y) =
        (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection y) ∧
      (∀ x, (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (eMt i t x)) =
        D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (eMt i t ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ
          ((A.fam.L i t).lPr (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ x)))) ∧
      Idx.TjL D (Y.tup t) ((i : ℕ) + 1) =
        (matLat ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t))
          ((A.fam.L i t).Tl (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t))).map
          ((eMt i t).toLinearMap.restrictScalars (𝓞 D.what₂.LL)) := by
  have h := exists_coord_tie R F X0 hC hOk hZ hS Y
  refine h.elim fun e he => ?_
  have hm : MtTie D A F.P0 F.ψ0 (R.toCx F).zs Y.tup e :=
    mtTie_of_clauses F.P0 F.ψ0 (R.toCx F).zs Y.tup e (fun i t => (he i t).2.1) (fun i t => (he i t).2.2.1) (fun i t => (he i t).2.2.2.1)
      (fun i t => (he i t).2.2.2.2.1)
  exact ⟨e, hm, fun i t => ⟨(he i t).1, (he i t).2.2.2.2.2⟩⟩
