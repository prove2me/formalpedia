-- Prove2me | Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:40:24.93466+00:00
-- url     : https://prove2.me/theorems/6e3f841d-ffb3-5249-aa8d-b1bc9129878a
-- title:
--   Exact Up To Span
-- statement:
--   Definitions and structural lemmas for Exact Up To Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/ExactUpToSpan.lean

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe v' u'
namespace CrystallineSemistableComparison.D
section Abs
variable {R : Type} [CommRing R] {p : ℕ}
theorem pf_ext {X Y : PfC p R} {f g : X ⟶ Y} (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g :=
  ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext h))
variable {T : Type u'} [Category.{v'} T] (j : T ⥤ PfC p R)
variable (A : PfC p R) (B : Type) [CommRing B] [Algebra R B] [Algebra A.obj B] [IsScalarTower R A.obj B] (hB : Pf p B)
  (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra R (K n)] [∀ n, Algebra A.obj (K n)] [∀ n, IsScalarTower R A.obj (K n)]
  (hK : ∀ n, Pf p (K n)) (ι : ∀ n, Fin n → (B →ₐ[A.obj] K n)) (hι : ∀ n, IsWP (ι n))
  (δ : ∀ n, Fin (n + 1) → (K n →ₐ[A.obj] K (n + 1)))
  (hδ : ∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i))
  (hrel : ∀ (n : ℕ) (k : Fin (n + 2)) (i : Fin (n + 1)),
    (δ (n + 1) (k.succAbove i)).comp (δ n (i.predAbove k)) = (δ (n + 1) k).comp (δ n i))
  (h0 : Function.Bijective (algebraMap A.obj (K 0))) (h1 : Function.Bijective (ι 1 0))
def univMap (n : ℕ) (X : PfC p R) (x : A ⟶ X) (y : Fin n → (pfOb (R := R) B hB ⟶ X))
    (hxy : ∀ i, pfFrom A B hB ≫ y i = x) : pfOb (R := R) (K n) (hK n) ⟶ X :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    { toRingHom := Classical.choose ((hι n).ex X.obj x.hom.hom.toRingHom (fun i => (y i).hom.hom.toRingHom)
        (fun i => RingHom.ext fun c => congrArg (fun φ => φ.hom.hom c) (hxy i)))
      commutes' := fun c => by
        have h := (Classical.choose_spec ((hι n).ex X.obj x.hom.hom.toRingHom (fun i => (y i).hom.hom.toRingHom)
          (fun i => RingHom.ext fun c => congrArg (fun φ => φ.hom.hom c) (hxy i)))).1
        rw [IsScalarTower.algebraMap_apply R A.obj (K n)]
        exact (RingHom.congr_fun h _).trans (x.hom.hom.commutes c) })
theorem univMap_spec (n : ℕ) (X : PfC p R) (x : A ⟶ X) (y : Fin n → (pfOb (R := R) B hB ⟶ X))
    (hxy : ∀ i, pfFrom A B hB ≫ y i = x) :
    (univMap A B hB K hK ι hι n X x y hxy).hom.hom.toRingHom.comp (algebraMap A.obj (K n)) = x.hom.hom.toRingHom ∧
      ∀ i, (univMap A B hB K hK ι hι n X x y hxy).hom.hom.toRingHom.comp (ι n i : B →+* K n) = (y i).hom.hom.toRingHom :=
  Classical.choose_spec ((hι n).ex X.obj x.hom.hom.toRingHom (fun i => (y i).hom.hom.toRingHom)
    (fun i => RingHom.ext fun c => congrArg (fun φ => φ.hom.hom c) (hxy i)))
def mkPowers : Powers j A where
  B := pfOb (R := R) B hB
  f := pfFrom A B hB
  K n := pfOb (R := R) (K n) (hK n)
  a n := pfFrom A (K n) (hK n)
  ι n i := pfHom ((ι n i).restrictScalars R)
  w n i := pf_ext fun c => (ι n i).commutes c
  δ n k := pfHom ((δ n k).restrictScalars R)
  aδ n k := pf_ext fun c => (δ n k).commutes c
  ιδ n k i := pf_ext fun c => AlgHom.congr_fun (hδ n k i) c
  rel n k i := pf_ext fun c => AlgHom.congr_fun (hrel n k i) c
  iso0 := by
    rw [← ObjectProperty.isIso_hom_iff]
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective (IsScalarTower.toAlgHom R A.obj (K 0)) h0)).isIso_hom
  iso1 := by
    rw [← ObjectProperty.isIso_hom_iff]
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective ((ι 1 0).restrictScalars R) h1)).isIso_hom
  univ n t x y hxy := by
    refine ⟨univMap A B hB K hK ι hι n (j.obj t) x y hxy, ⟨?_, fun i => ?_⟩, fun z hz => ?_⟩
    · exact pf_ext fun c => RingHom.congr_fun (univMap_spec A B hB K hK ι hι n (j.obj t) x y hxy).1 c
    · exact pf_ext fun c => RingHom.congr_fun ((univMap_spec A B hB K hK ι hι n (j.obj t) x y hxy).2 i) c
    · have hs := univMap_spec A B hB K hK ι hι n (j.obj t) x y hxy
      exact pf_ext fun c => RingHom.congr_fun ((hι n).uniq (j.obj t).obj z.hom.hom.toRingHom
        (univMap A B hB K hK ι hι n (j.obj t) x y hxy).hom.hom.toRingHom
        (RingHom.ext fun c => (congrArg (fun φ => φ.hom.hom c) hz.1).trans (RingHom.congr_fun hs.1 c).symm)
        (fun i => RingHom.ext fun c => (congrArg (fun φ => φ.hom.hom c) (hz.2 i)).trans
          (RingHom.congr_fun (hs.2 i) c).symm)) c
end Abs
end CrystallineSemistableComparison.D


