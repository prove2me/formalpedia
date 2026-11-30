-- Prove2me | Definitions.hex_08.hex_4c.Def_Development_EtaleCohomology_EtaleTrace_LCoprodInjPf
-- name    : Development_EtaleCohomology_EtaleTrace_LCoprodInjPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:40.054629+00:00
-- url     : https://prove2.me/theorems/084c22c4-c91e-5a29-9850-3751b42e77b0
-- title:
--   LCoprod Inj Pf
-- statement:
--   Definitions and structural lemmas for LCoprod Inj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoprodInjPf.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.EtaleTrace
def LCoprodEmpty : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (E : Scheme.{0}), IsInitial E → ∀ (N : ℤ) (u : V l E N), u = 0
def LCoprodTwo : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] {A B E : Scheme.{0}} (i : A ⟶ E) (j : B ⟶ E),
  IsColimit (BinaryCofan.mk i j) → ∀ (N : ℤ) (u : V l E N), pb l i N u = 0 → pb l j N u = 0 → u = 0
def splitCofan {n : ℕ} {W : Fin (n + 1) → Scheme.{0}} {E : Scheme.{0}} (ι : ∀ i, W i ⟶ E)
    (hc : IsColimit (Cofan.mk E ι)) :
    IsColimit (BinaryCofan.mk (ι 0) (Sigma.desc (fun i : Fin n => ι i.succ))) :=
  BinaryCofan.IsColimit.mk _
    (fun {T} f g => hc.desc (Cofan.mk T (Fin.cases (motive := fun i => W i ⟶ T) f (fun i => Sigma.ι (fun i : Fin n => W i.succ) i ≫ g))))
    (fun {T} f g => by
      have := hc.fac (Cofan.mk T (Fin.cases (motive := fun i => W i ⟶ T) f (fun i => Sigma.ι (fun i : Fin n => W i.succ) i ≫ g))) ⟨0⟩
      exact this)
    (fun {T} f g => by
      show Sigma.desc (fun i : Fin n => ι i.succ) ≫ hc.desc (Cofan.mk T (Fin.cases (motive := fun i => W i ⟶ T) f (fun i => Sigma.ι (fun i : Fin n => W i.succ) i ≫ g))) = g
      apply Sigma.hom_ext
      intro i
      have := hc.fac (Cofan.mk T (Fin.cases (motive := fun i => W i ⟶ T) f (fun i => Sigma.ι (fun i : Fin n => W i.succ) i ≫ g))) ⟨i.succ⟩
      rw [Sigma.ι_desc_assoc]
      exact this)
    (fun {T} f g (m : E ⟶ T) h1 h2 => by
      apply hc.hom_ext
      rintro ⟨i⟩
      rw [hc.fac]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h1
      · have h2' : Sigma.desc (fun i : Fin n => ι i.succ) ≫ m = g := h2
        show ι i.succ ≫ m = Sigma.ι (fun i : Fin n => W i.succ) i ≫ g
        rw [← h2', ← Category.assoc, Sigma.ι_desc])
def LEmptyH : Prop := Base → ∀ (R : Type) [CommRing R] (E : Scheme.{0}), IsInitial E → ∀ (F : Shv R) (n : ℤ),
  Subsingleton (H R (sch.obj E) F n)
def LTwoH : Prop := Base → ∀ (R : Type) [CommRing R] {A B E : Scheme.{0}} (i : A ⟶ E) (j : B ⟶ E),
  IsColimit (BinaryCofan.mk i j) → ∀ (F : Shv R) (n : ℤ) (x : H R (sch.obj E) F n),
  pull R (sch.map i) F n x = 0 → pull R (sch.map j) F n x = 0 → x = 0
def LFreeEmpty : Prop := ∀ (R : Type) [CommRing R] (E : Scheme.{0}), IsInitial E → IsZero ((free R).obj (yoneda.obj E))
end LateralTheory.EtaleTrace
end


