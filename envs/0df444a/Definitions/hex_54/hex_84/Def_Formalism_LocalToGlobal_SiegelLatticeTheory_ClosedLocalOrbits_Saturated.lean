-- Prove2me | Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:52:41.593748+00:00
-- url     : https://prove2.me/theorems/548410af-d283-4244-a521-ee9d8217aa6e
-- title:
--   Saturated
-- statement:
--   Definitions and structural lemmas for Saturated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem isom_apply {β : S.V ≃ₗ[E] S.V} (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (x y : S.V) :
    S.hT (β x) (β y) = S.hT x y := by
  exact hβ x y
theorem mem_gmap_iff (β : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.gmap β L ↔ β.symm x ∈ L := by
  unfold Formalism.HermitianLatticesTheory.gmap
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : β y = x := hyx
    rw [← hyx', LinearEquiv.symm_apply_apply]
    exact hy
  · intro h
    exact ⟨β.symm x, h, β.apply_symm_apply x⟩
def mapFlag (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E} (F : FlagG S r T) : FlagG S r T where
  e a := β (F.e a)
  z := β F.z
  e_indep := F.e_indep.map' (β : S.V →ₗ[E] S.V) β.ker
  e_iso a b := by rw [isom_apply hβ]; exact F.e_iso a b
  z_orth a := by rw [isom_apply hβ]; exact F.z_orth a
  z_norm := by rw [isom_apply hβ]; exact F.z_norm
def mapL (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E} (F : LFlag S r T) : LFlag S r T :=
  ⟨mapFlag β hβ F.fl, β F.zt⟩
def AutF {T : E} (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) : Set (S.V ≃ₗ[E] S.V) :=
  {β | IsAutLam S Λ β ∧ (∀ a, β (frame F a) = frame F a) ∧ β F.zt = F.zt}
theorem mem_AutF {T : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {β : S.V ≃ₗ[E] S.V} :
    β ∈ AutF Λ F ↔ IsAutLam S Λ β ∧ (∀ a, β (frame F a) = frame F a) ∧ β F.zt = F.zt := by
  exact Iff.rfl
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
theorem AutF.isom (β : AutF Λ F) : (β : S.V ≃ₗ[E] S.V) ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
  exact (mem_AutF.mp β.2).1.1
theorem AutF.lam (β : AutF Λ F) : Formalism.HermitianLatticesTheory.gmap (β : S.V ≃ₗ[E] S.V) Λ = Λ := by
  exact (mem_AutF.mp β.2).1.2
def act (β : AutF Λ F) (F' : LFlag S r T') : LFlag S r T' := mapL β.1 (AutF.isom β) F'
theorem one_mem_AutF : (1 : S.V ≃ₗ[E] S.V) ∈ AutF Λ F := by
  refine mem_AutF.mpr (And.intro (And.intro (Subgroup.one_mem _) ?_) (And.intro (fun a => rfl) rfl))
  ext x
  rw [mem_gmap_iff]
  exact Iff.rfl
def IsoInv (Q : Submodule (𝓞 E) S.V → LFlag S r T → LFlag S r T' → Prop) : Prop :=
  ∀ (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T)
    (F' : LFlag S r T'), Q (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) (mapL β hβ F') ↔ Q Λ F F'
variable (Λ F) in

def Inv (Q : LFlag S r T' → Prop) : Prop := ∀ (β : AutF Λ F) (F' : LFlag S r T'), Q (act β F') ↔ Q F'
variable (Λ) in

def IotaG (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') (l' l : S.V) : Prop :=
  l' ∈ Lrep Λ F' ∧ l ∈ Lrep Λ F ∧ l - l' ∈ NgX Λ g F F'
variable (Λ) in

def IotaRestrictionOrthogonal (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') (l' l : S.V) : Prop :=
  IotaG Λ g F F' l' l ∧ S.hT F'.fl.z l' = 0 ∧ S.hT F.fl.z l = 0
variable (Λ) in

def BBneP (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T') (P : HeightOneSpectrum (𝓞 E)) : Prop :=
  (((g : 𝓞 E) ∈ P.asIdeal) → ∀ ξ, AdmWit Λ g F F' ξ →
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ F F') ≠
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ))) ∧
  (((g : 𝓞 E) ∉ P.asIdeal) →
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ F F') ≠ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UU Λ F F')))
variable (Λ F) in

def MplusIndep (g : ℕ) (F' : LFlag S r T') : Prop :=
  IsLift Λ F → IsFixedConv Λ g F → ∀ P : HeightOneSpectrum (𝓞 E), ((g : 𝓞 E) ∈ P.asIdeal) → ∀ ξ₁ ξ₂,
    AdmWit Λ g F F' ξ₁ → AdmWit Λ g F F' ξ₂ →
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ₁) =
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ₂))
variable (S r) in

def GenIso (g : ℕ) : Prop :=
  ∀ T T' : E, IsoInv (S := S) (r := r) (T := T) (T' := T') (fun Λ F F' => IsGeneric Λ g F F')
variable (S r) in

def RelIso (K : Type) [Field K] [Algebra K E] : Prop :=
  ∀ T T' : E, IsoInv (S := S) (r := r) (T := T) (T' := T') (fun _ F F' => Relevant K F.fl F'.fl)
variable (S r) in

def FeqFIso : Prop :=
  ∀ T T' : E, IsoInv (S := S) (r := r) (T := T) (T' := T')
    (fun Λ F F' => ∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame F' a)
variable (S r) in

def BBIso (g : ℕ) : Prop :=
  ∀ (T T' : E) (P : HeightOneSpectrum (𝓞 E)),
    IsoInv (S := S) (r := r) (T := T) (T' := T') (fun Λ F F' => BBneP Λ g F F' P)
variable (S r) in

def IotaIso (g : ℕ) : Prop :=
  ∀ (T T' : E) (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (Λ : Submodule (𝓞 E) S.V)
    (F : LFlag S r T) (F' : LFlag S r T') (l' l : S.V),
    IotaG (Formalism.HermitianLatticesTheory.gmap β Λ) g (mapL β hβ F) (mapL β hβ F') (β l') (β l) ↔ IotaG Λ g F F' l' l
variable (S r) in

def DCIso : Prop :=
  ∀ (T T' : E) (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (Λ : Submodule (𝓞 E) S.V)
    (F : LFlag S r T) (F₁ F₂ : LFlag S r T'),
    DCRel (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) (mapL β hβ F₁) (mapL β hβ F₂) ↔ DCRel Λ F F₁ F₂
variable (S r) in

def IotaZ (g : ℕ) : Prop :=
  ∀ (T T' : E) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T'),
    IsLift Λ F → IsLift Λ F' → IsAdmissible Λ g F F' → IotaG Λ g F F' F'.fl.z F.fl.z
variable {P : LFlag S r T' → Prop}
variable (Λ F P) in

def IsSat (TT : Set (TermQ Λ F P)) : Prop :=
  ∀ (β : AutF Λ F) (x : Carrier P) (h : P (act β x.1)), mk Λ F P x ∈ TT → mk Λ F P ⟨act β x.1, h⟩ ∈ TT
variable (Λ F P) in

def famOf (Q : LFlag S r T' → Prop) : Set (TermQ Λ F P) := {t | ∃ F', Rep Λ F P t F' ∧ Q F'}
variable (Λ F P) in

def QFun (Q : LFlag S r T' → Prop) : Prop := ∀ x y : Carrier P, Rel Λ F P x y → (Q x.1 ↔ Q y.1)
def latSpan (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (v : Fin r → S.V) :
    Submodule (𝓞 E) S.V :=
  Submodule.span (𝓞 E) {y | ∃ (a : Fin r) (x : E), x ∈ aa a ∧ y = x • v a}
def IsSplitBy (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V) : Prop :=
  ∃ (f : Fin r → S.V) (L : Submodule (𝓞 E) S.V),
    (∀ a b, S.hT (f a) (f b) = 0) ∧ (∀ a b, S.hT (F0.e a) (f b) = if a = b then 1 else 0) ∧
    (∀ x ∈ L, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (f a) x = 0) ∧ F0.z ∈ L ∧
    Λ = latSpan aa F0.e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def BBneF (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (p : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∃ P : HeightOneSpectrum (𝓞 D.host.E),
    P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal ∧ BBneP Λ (gS D) F F' P
def PDIso : Prop :=
  ∀ (u' : D.what₂.Word) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)),
    PD D (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) u' (mapL β hβ F') ↔ PD D Λ F u' F'
def BBFun (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      QFun Λ (lf D F0) (PD D Λ (lf D F0) u') (fun F' => BBneP Λ (gS D) (lf D F0) F' P)
def aaS (a : Fin D.R.rS) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
  ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ)))
def IsSplitRow {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Prop :=
  IsSplitBy (aaS D) F0 Λ
def AutFInduces (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Prop :=
  IsRowLat D F0 Λ → IsSplitRow D F0 Λ → autLz D F0 Λ =
    {φ | ∃ β ∈ AutF Λ (lf D F0), ∀ (x : perpS (VS D) F0.X) (hx : β x.1 ∈ perpS (VS D) F0.X),
      φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨β x.1, hx⟩}
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def termBBne (t : Term D u u' F0 what₂) (p : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∃ F', Rep _ _ _ t.cls F' ∧ BBneF D t.lam (lf D F0) F' p
def TSat (TT : Set (Term D u u' F0 what₂)) : Prop :=
  ∀ t ∈ TT, ∀ (β : AutF t.lam (lf D F0)) (x : Carrier (PD D t.lam (lf D F0) u'))
    (h : PD D t.lam (lf D F0) u' (act β x.1)), mk _ _ _ x = t.cls →
      (⟨t.lam, t.mem, mk _ _ _ ⟨act β x.1, h⟩⟩ : Term D u u' F0 what₂) ∈ TT
end D7
end Formalism.L2.SG.Saturated


