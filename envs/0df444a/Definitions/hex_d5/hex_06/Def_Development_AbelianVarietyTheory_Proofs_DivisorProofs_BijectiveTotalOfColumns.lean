-- Prove2me | Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:06:50.449347+00:00
-- url     : https://prove2.me/theorems/d506f2ea-6ca3-5df5-ab88-91dd1e5b0660
-- title:
--   Bijective Total Of Columns
-- statement:
--   Definitions and structural lemmas for Bijective Total Of Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.ColFilt
section Abstract
variable {A B : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
def ConeAcyclic (dA : ∀ n m, A n →+ A m) (dB : ∀ n m, B n →+ B m) (Φ : ∀ n, A n →+ B n) : Prop :=
  ∀ n₀ n₁ n₂ n₃ : ℤ, n₀ + 1 = n₁ → n₁ + 1 = n₂ → n₂ + 1 = n₃ → ∀ (x : A n₂) (y : B n₁),
    dA n₂ n₃ x = 0 → Φ n₂ x = dB n₁ n₂ y → ∃ (v : A n₁) (w : B n₀), x = dA n₁ n₂ v ∧ y = Φ n₁ v + dB n₀ n₁ w
structure IsFilt {G : ℤ → ℤ → Type*} [∀ p n, AddCommGroup (G p n)] (d : ∀ n m, A n →+ A m)
    (g : ∀ p n m, G p n →+ G p m) (F : ℤ → ∀ n, AddSubgroup (A n)) (r : ∀ p n m, n + p = m → (A n →+ G p m)) : Prop where
  dd : ∀ n m k x, d m k (d n m x) = 0
  dF : ∀ p n m, n + 1 = m → ∀ x ∈ F p n, d n m x ∈ F p m
  rd : ∀ p n m n' m' (hn : n + p = n') (hm : m + p = m'), n + 1 = m → ∀ x ∈ F p n,
    r p m m' hm (d n m x) = g p n' m' (r p n n' hn x)
  mono : ∀ p q n, p ≤ q → F p n ≤ F q n
  ker : ∀ p n m (h : n + p = m), ∀ x ∈ F p n, r p n m h x = 0 ↔ x ∈ F (p - 1) n
  surj : ∀ p n m (h : n + p = m) (y : G p m), ∃ x ∈ F p n, r p n m h x = y
  top : ∀ n x, x ∈ F 0 n
  bot : ∀ n, ∃ N, ∀ x ∈ F N n, x = 0
variable {GA GB : ℤ → ℤ → Type*} [∀ p n, AddCommGroup (GA p n)] [∀ p n, AddCommGroup (GB p n)]
  {dA : ∀ n m, A n →+ A m} {gA : ∀ p n m, GA p n →+ GA p m} {FA : ℤ → ∀ n, AddSubgroup (A n)}
  {rA : ∀ p n m, n + p = m → (A n →+ GA p m)}
  {dB : ∀ n m, B n →+ B m} {gB : ∀ p n m, GB p n →+ GB p m} {FB : ℤ → ∀ n, AddSubgroup (B n)}
  {rB : ∀ p n m, n + p = m → (B n →+ GB p m)}
end Abstract
section Classes
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
def dC (K I : CochainComplex C ℤ) (n m : ℤ) : Cochain K I n →+ Cochain K I m :=
  AddMonoidHom.mk' (δ n m) (δ_add n m)
def dPi {J : Type*} (K : CochainComplex C ℤ) (I : J → CochainComplex C ℤ) (e : J → ℤ) (n m : ℤ) :
    (∀ j, Cochain K (I j) (n - e j)) →+ ∀ j, Cochain K (I j) (m - e j) :=
  AddMonoidHom.mk' (fun α j => δ _ _ (α j)) (fun _ _ => funext fun _ => δ_add _ _ _ _)
variable {J : Type*} {K K' I' : CochainComplex C ℤ} {I : J → CochainComplex C ℤ} {e : J → ℤ}
  (Φ : ∀ n, (∀ j, Cochain K (I j) (n - e j)) →+ Cochain K' I' n)
end Classes
section Columns
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
structure IsColumns (K : CochainComplex C ℤ) (Col : ℤ → CochainComplex C ℤ)
    (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t)) : Prop where
  ext : ∀ (t : ℤ) {Y : C} (f : K.X t ⟶ Y), (∀ p k h, ι p k t h ≫ f = 0) → f = 0
  desc : ∀ (p k t : ℤ) (h : p + k = t) {Y : C} (g : (Col p).X k ⟶ Y),
    ∃ f : K.X t ⟶ Y, ι p k t h ≫ f = g ∧ ∀ c l h', c ≠ p → ι c l t h' ≫ f = 0
  diff : ∀ (p k t k' t' : ℤ) (h : p + k = t) (h' : p + k' = t'), k + 1 = k' → ∀ {Y : C} (f : K.X t' ⟶ Y),
    (∀ c l h'', p < c → ι c l t' h'' ≫ f = 0) →
      ι p k t h ≫ K.d t t' ≫ f = p.negOnePow • (Col p).d k k' ≫ ι p k' t' h' ≫ f
  isZero : ∀ p k, 0 < p ∨ 0 < k → IsZero ((Col p).X k)
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
def van (p n : ℤ) : AddSubgroup (Cochain K I n) where
  carrier := {α | ∀ c k t h q hq, p < c → ι c k t h ≫ α.v t q hq = 0}
  zero_mem' := by intro c k t h q hq _; simp
  add_mem' := by intro α β hα hβ c k t h q hq hc; simp [hα c k t h q hq hc, hβ c k t h q hq hc]
  neg_mem' := by intro α hα c k t h q hq hc; simp [hα c k t h q hq hc]
def restr (p n m : ℤ) (h : n + p = m) : Cochain K I n →+ Cochain (Col p) I m :=
  AddMonoidHom.mk' (fun α => Cochain.mk fun k q hq => ι p k (p + k) rfl ≫ α.v (p + k) q (by omega))
    (fun α β => by ext k q hq; simp)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
def vanPi (p n : ℤ) : AddSubgroup (∀ j, Cochain K (Ij j) (n - e j)) :=
  AddSubgroup.pi Set.univ fun j => van ι (Ij j) p (n - e j)
def restrPi (p n m : ℤ) (h : n + p = m) :
    (∀ j, Cochain K (Ij j) (n - e j)) →+ ∀ j, Cochain (Col p) (Ij j) (m - e j) :=
  AddMonoidHom.mk' (fun α j => restr ι (Ij j) p (n - e j) (m - e j) (by omega) (α j))
    (fun _ _ => funext fun _ => map_add _ _ _)
variable {ι}
variable [HasZeroObject C]
def ιTerm (L : CochainComplex C ℤ) (p k t : ℤ) (h : p + k = t) :
    ((CochainComplex.singleFunctor C 0).obj (L.X p)).X k ⟶ L.X t :=
  if hk : k = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (L.X p) k hk).hom ≫
    (L.XIsoOfEq (show p = t by omega)).hom else 0
end Columns
section Sheaves
open GlobalTheory.EtC
end Sheaves
section Totals
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
end Totals
end GlobalTheory.ColFilt
end


