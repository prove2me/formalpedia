-- Prove2me | solution 1 for GlobalTheory.T.rowReduction_surjective_latticeVectors_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:13:31.435424+00:00
-- url     : https://prove2.me/submissions/526a6b84-ad7d-4e0e-87e1-d1ccfa560efe

import Mathlib
import Definitions.hex_3c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowReductionSurjectiveLatticeVectorsPlaces
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowReductionSurjectiveLatticeVectorsPlacesStatement
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_6e.hex_cf.Thm_GlobalTheory_AdjDatumNe_exists_half_frMapAdj
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_Ker_HatLat_hatA_tens
import Theorems.hex_2f.hex_e3.Thm_GlobalTheory_LatticeStable_liftFin_tmul
import Theorems.hex_92.hex_08.Thm_GlobalTheory_LatticeStable_mul_pair_tmul
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_d8.hex_61.Thm_GlobalTheory_RowOnto_adjA_add
import Theorems.hex_f7.hex_00.Thm_GlobalTheory_RowOnto_adjA_finW_row
import Theorems.hex_5f.hex_22.Thm_GlobalTheory_RowOnto_exists_row
import Theorems.hex_9c.hex_5e.Thm_GlobalTheory_RowOnto_redM_congr
import Theorems.hex_3a.hex_cb.Thm_GlobalTheory_RowOnto_redM_sub
import Theorems.hex_e1.hex_d1.Thm_GlobalTheory_SW_TensLat_mem_tens_stdL
import Theorems.hex_ba.hex_2e.Thm_P2M_GlobalTheory_RowOnto_fullStd__7b1459762a02
import Theorems.hex_f4.hex_e4.Thm_P2M_GlobalTheory_RowOnto_intAE_le_top__6b0890eb5fc9
import Theorems.hex_ad.hex_04.Thm_P2M_GlobalTheory_RowOnto_nsmul_mem_hatA__2e38bf8ae8fa
import Theorems.hex_19.hex_ba.Thm_P2M_GlobalTheory_RowOnto_partAt_add__0ab53096c40b
import Theorems.hex_71.hex_58.Thm_P2M_GlobalTheory_RowOnto_partAt_of_isHalf__baad87c6e6fb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.RowOnto
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}
theorem partAt_mem_hatA' (S T : HSp D) (I : Ideal (𝓞 D.host.E)) (L : Lt D.host.E T.rank) (w : AE D)
    (hw : finPart D w ∈ AddSubgroup.closure {y | ∃ a ∈ intAf D.host.F, ∃ x : 𝓞 D.host.E, x ∈ I ∧
      y = a ⊗ₜ[D.host.F] (x : D.host.E)})
    {u : WO S T} (hu : u ∈ hatA S T (tens (stdL D.host.E S.rank) L)) :
    partAt w u ∈ hatA S T (tens (stdL D.host.E S.rank) (I • L)) := by
  let Ψ : WO S T →+ WO S T := AddMonoidHom.mk' (fun u => partAt w u)
    fun x y => Matrix.ext fun i j => mul_add w (x i j) (y i j)
  have main : hatA S T (tens (stdL D.host.E S.rank) L) ≤
      (hatA S T (tens (stdL D.host.E S.rank) (I • L))).comap Ψ := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨α, hα, y, hy, rfl⟩
    let Φ : Af D.host.F ⊗[D.host.F] D.host.E →+ WO S T := AddMonoidHom.mk'
      (fun z => Matrix.of fun a k => GlobalTheory.LatticeStable.liftMul D (α ⊗ₜ[D.host.F] y k a) z)
      fun z z' => Matrix.ext fun a k => (GlobalTheory.LatticeStable.liftMul D _).map_add z z'
    have hle : AddSubgroup.closure {y | ∃ a ∈ intAf D.host.F, ∃ x : 𝓞 D.host.E, x ∈ I ∧
        y = a ⊗ₜ[D.host.F] (x : D.host.E)} ≤ (hatA S T (tens (stdL D.host.E S.rank) (I • L))).comap Φ := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨β, hβ, o, ho, rfl⟩
      refine AddSubgroup.subset_closure ⟨β * α, fun v => ?_, (o : D.host.E) • y, ?_, ?_⟩
      · rw [map_mul]; exact mul_mem (hβ v) (hα v)
      · rw [GlobalTheory.SW.TensLat.mem_tens_stdL] at hy ⊢
        intro k
        have := Submodule.smul_mem_smul ho (hy k)
        exact this
      · ext a k
        change GlobalTheory.LatticeStable.liftFin D ((β ⊗ₜ[D.host.F] (o : D.host.E)) * (α ⊗ₜ[D.host.F] y k a)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, GlobalTheory.LatticeStable.liftFin_tmul]
        simp [Matrix.smul_apply]
    have e : Ψ (Matrix.of fun a k => pairA D.host.F 0 α ⊗ₜ[D.host.F] y k a) = Φ (finPart D w) :=
      Matrix.ext fun a k => GlobalTheory.LatticeStable.mul_pair_tmul D w α _
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, e]
    exact hle hw
  exact main hu
end GlobalTheory.RowOnto
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.RowOnto
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}
set_option maxHeartbeats 3000000
theorem rowReduction_surjective_over_adelicFrames {S T : HSp D} (C : Ctx S T) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D) (he : IsIdemSum e (Pg ∪ Q)) (a b : AE D) (hb : a * b = e)
    (hgen : IsGen C βS βT Pg Q e a) (h2' : liftI Pg Q ≠ ⊥) (hT : T.rank ≠ 0) (hn : T.rank ≤ S.rank)
    (t : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Fin T.rank → Formalism.L2.DIV.kP PP) :
    ∃ v ∈ C.X.Λ, ∀ PP ∈ Pg ∪ Q, rowRed T βT a e PP v = t PP := by
  have hS : 0 < S.rank := by omega
  have he2 : e * e = e := GlobalTheory.PlaceVec.idemSum_mul_self he
  obtain ⟨R, hRint, hRe, hRred⟩ := exists_row (S := S) Pg Q e he ⟨0, hS⟩ t
  obtain ⟨x, hxh, hx⟩ := GlobalTheory.AdjDatumNe.exists_half_frMapAdj S T βS βT he2 ((βS⁻¹).val * (toEAf D b • R))
  have hadj : adjA S T βS βT a x = R := by
    unfold adjA
    rw [hx, Matrix.mul_smul, ← Matrix.mul_assoc, βS.mul_inv, Matrix.one_mul]
    ext i j
    change toEAf D a * (toEAf D e * (toEAf D b * R i j)) = R i j
    rw [mul_left_comm, ← mul_assoc (toEAf D a), ← map_mul, hb, hRe, hRe]
  have hxA := ((hgen x hxh).1).1 (hadj ▸ hRint)
  obtain ⟨-, -, hst, -⟩ := HatLat.hatA_tens D S T C (stdL D.host.E S.rank) C.X.Λ (fullStd' S.rank)
    ⟨C.X.Λ_fg, C.X.Λ_span⟩
  have hM0 : 0 < Ideal.absNorm (liftI Pg Q) := Nat.pos_of_ne_zero fun h => h2' (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨y, hy, u', hu', hxu⟩ := (hst x hxA).2 _ hM0
  have hz := nsmul_mem_hatA' S T (Ideal.absNorm_mem (liftI Pg Q)) C.X.Λ hu'
  have hc2 : cA D e * cA D e = cA D e := by rw [← map_mul, he2]
  have hcI := intAE_le_top' (GlobalTheory.AdIdem.idempotent_mem_intAE D (finPart D (cA D e)) (by rw [← map_mul, hc2]))
  have hpz : partAt (cA D e) (Ideal.absNorm (liftI Pg Q) • u') ∈
      hatA S T (tens (stdL D.host.E S.rank) (liftI Pg Q • C.X.Λ)) := by
    have := partAt_mem_hatA' S T ⊤ _ (cA D e) hcI hz
    rwa [Submodule.top_smul] at this
  have hpzh : IsHalf (cA D e) (partAt (cA D e) (Ideal.absNorm (liftI Pg Q) • u')) :=
    fun i j => by simp only [partAt, Matrix.map_apply, ← mul_assoc, hc2]
  obtain ⟨hzint, hzred⟩ := ((hgen _ hpzh).2).2 hpz
  have hsplit : adjA S T βS βT a (partAt (cA D e) (finW S T y)) =
      R - adjA S T βS βT a (partAt (cA D e) (Ideal.absNorm (liftI Pg Q) • u')) := by
    rw [eq_sub_iff_add_eq, ← adjA_add, ← partAt_add', ← hxu, partAt_of_isHalf' hxh, hadj]
  refine ⟨y ⟨0, hS⟩, (GlobalTheory.SW.TensLat.mem_tens_stdL _ _).1 hy ⟨0, hS⟩, fun PP hPP => funext fun j => ?_⟩
  show redM PP (rowAdj T βT a e (y ⟨0, hS⟩)) 0 j = t PP j
  rw [redM_congr PP _ (adjA S T βS βT a (partAt (cA D e) (finW S T y))) 0 ⟨0, hS⟩ j j
    (adjA_finW_row S T C.m.gS βS βT a e y ⟨0, hS⟩ j).symm, hsplit, redM_sub PP hRint hzint, hzred PP hPP,
    Matrix.sub_apply, Matrix.zero_apply, sub_zero, hRred PP hPP j]
end GlobalTheory.RowOnto
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.RowOnto
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}
theorem rowRed_onto : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (hn : T.rank ≤ S.rank) (ΛT : Lt D.host.E T.rank), IsSelfDualC T ΛT → IsAA C.X.Λ ΛT → ∀ (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)), Formalism.L2.DIV.IsFrame βS (stdL D.host.E S.rank) → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ), Pg.Nonempty → (∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ e : AE D, IsIdemSum e (Pg ∪ Q) → ∀ (a : AE D) (k₀ : GA D S), (∃ b : AE D, a * b = e) → GlobalTheory.LiftLevel.IsMover S T βS βT e a k₀ → GlobalTheory.LiftLevel.IsGen C βS βT Pg Q e a → GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊤ → GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊥ → IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (conjI (GlobalTheory.LiftLevel.liftI Pg Q)) → IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (Ideal.span {2}) → ∀ t : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Fin T.rank → Formalism.L2.DIV.kP PP, ∃ v ∈ C.X.Λ, ∀ PP ∈ Pg ∪ Q, GlobalTheory.LiftDat.rowRed T βT a e PP v = t PP := by
  intro D S T C hn ΛT hsd hAA βS βT hβS hβT Pg Q ξ hPg h2 e he a k₀ hab hmov hgen h1 h2' h3 h4 t
  by_cases hT : T.rank = 0
  · exact ⟨0, zero_mem _, fun PP _ => funext fun j => absurd j.2 (by omega)⟩
  obtain ⟨b, hb⟩ := hab
  exact rowReduction_surjective_over_adelicFrames C βS βT Pg Q e he a b hb hgen h2' hT hn t
end GlobalTheory.RowOnto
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (hn : T.rank ≤ S.rank) (ΛT : Lt D.host.E T.rank), IsSelfDualC T ΛT → IsAA C.X.Λ ΛT → ∀ (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)), Formalism.L2.DIV.IsFrame βS (stdL D.host.E S.rank) → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ), Pg.Nonempty → (∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ e : AE D, IsIdemSum e (Pg ∪ Q) → ∀ (a : AE D) (k₀ : GA D S), (∃ b : AE D, a * b = e) → GlobalTheory.LiftLevel.IsMover S T βS βT e a k₀ → GlobalTheory.LiftLevel.IsGen C βS βT Pg Q e a → GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊤ → GlobalTheory.LiftLevel.liftI Pg Q ≠ ⊥ → IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (conjI (GlobalTheory.LiftLevel.liftI Pg Q)) → IsCoprime (GlobalTheory.LiftLevel.liftI Pg Q) (Ideal.span {2}) → ∀ t : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Fin T.rank → Formalism.L2.DIV.kP PP, ∃ v ∈ C.X.Λ, ∀ PP ∈ Pg ∪ Q, GlobalTheory.LiftDat.rowRed T βT a e PP v = t PP := by
  first | exact @GlobalTheory.RowOnto.rowRed_onto | exact GlobalTheory.RowOnto.rowRed_onto | (intros; apply GlobalTheory.RowOnto.rowRed_onto <;> assumption)
