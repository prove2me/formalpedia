-- Prove2me | Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:48.627012+00:00
-- url     : https://prove2.me/theorems/2ce96d2f-4399-5dee-9fe8-5e731b08fff3
-- title:
--   Coords
-- statement:
--   Definitions and structural lemmas for Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/Coords.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
structure QMor (Φ : PDF R C) (Φ' : PDF R C') (c : IdF Φ'.A) where
  G : C' ⥤ C
  ρ : ∀ T : C', Φ.A.obj (G.obj T) →ₐ[R] Φ'.A.obj T ⧸ c.S T
  inj : ∀ T, Function.Injective (ρ T)
  nat : ∀ {T T' : C'} (φ : T ⟶ T') (x : Φ.A.obj (G.obj T)) (y : Φ'.A.obj T), ρ T x = Ideal.Quotient.mk _ y →
    ρ T' ((Φ.A.map (G.map φ)).hom x) = Ideal.Quotient.mk _ ((Φ'.A.map φ).hom y)
  dp : ∀ (T : C') (k : ℕ) (x : Φ.A.obj (G.obj T)) (y : Φ'.A.obj T), x ∈ Φ.J.S _ → y ∈ Φ'.J.S T → ρ T x = Ideal.Quotient.mk _ y →
    ρ T (Φ.dp k x) = Ideal.Quotient.mk _ (Φ'.dp k y)
variable {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
def QMor.o (m : QMor Φ Φ' c) (b : IdF Φ'.A) (h : ∀ T, c.S T ≤ b.S T) :
    CH.Mor (CH.modF Φ.A) (sq (IdF.top Φ'.A) b) (RingHom.id R) where
  G := m.G
  τ T :=
    { toFun := fun x => ⟨Ideal.Quotient.factor (h T) (m.ρ T x), by
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.factor (h T) (m.ρ T x))
        rw [← hy]
        exact Ideal.mem_map_of_mem _ trivial⟩
      map_add' := fun x y => Subtype.ext (by
        change Ideal.Quotient.factor (h T) (m.ρ T ((show Φ.A.obj _ from x) + (show Φ.A.obj _ from y))) = _
        rw [map_add, map_add]; rfl)
      map_smul' := fun r x => Subtype.ext (by
        change Ideal.Quotient.factorₐ R (h T) (m.ρ T (r • (show Φ.A.obj _ from x))) = r • Ideal.Quotient.factorₐ R (h T) (m.ρ T x)
        rw [map_smul, map_smul]) }
  nat φ x := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (m.ρ _ x)
    refine Subtype.ext ?_
    change Ideal.Quotient.factor (h _) (m.ρ _ ((Φ.A.map (m.G.map φ)).hom x)) =
      Ideal.quotientMapₐ _ (Φ'.A.map φ).hom (fun _ hx => b.map_mem φ hx) (Ideal.Quotient.factor (h _) (m.ρ _ x))
    rw [m.nat φ x y hy.symm, ← hy]
    rfl
def QMor.Fr (m : QMor Φ Φ' c) {d : ℕ} (E : Frame Φ d) (E' : Frame Φ' d) (e : E.D ⟶ m.G.obj E'.D) : Prop :=
  ∀ (i : Fin d) {T : C'} (s s' : E'.D ⟶ T), m.ρ T (E.τ i (e ≫ m.G.map s) (e ≫ m.G.map s')) = Ideal.Quotient.mk _ (E'.τ i s s')
structure PDF.Mul (Φ : PDF R C) : Prop where
  smul : ∀ (T : C) (k : ℕ) (a x : Φ.A.obj T), x ∈ Φ.J.S T → Φ.dp k (a * x) = a ^ k * Φ.dp k x
  mul : ∀ (T : C) (i j : ℕ) (x : Φ.A.obj T), x ∈ Φ.J.S T → Φ.dp i x * Φ.dp j x = ((i + j).choose i : Φ.A.obj T) * Φ.dp (i + j) x
def Frame.Coords {d : ℕ} (E : Frame Φ d) (t : Fin d → Φ.A.obj E.D) : Prop :=
  ∀ (i : Fin d) {T : C} (s s' : E.D ⟶ T), E.τ i s s' = (Φ.A.map s').hom (t i) - (Φ.A.map s).hom (t i)
end CrystallineSemistableComparison.Pb


