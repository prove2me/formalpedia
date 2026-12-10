-- Prove2me | Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
-- name    : Formalism_LocalToGlobal_Columns_LevPackPSameCar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T06:14:58.682875+00:00
-- url     : https://prove2.me/theorems/abcaf9af-8212-5fff-a37a-fab805cd9f73
-- title:
--   Lev Pack PSame Car
-- statement:
--   Definitions and structural lemmas for Lev Pack PSame Car, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackPSameCar.lean

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_5f.Thm_Formalism_L2_Col_levLoc_of_princ
import Theorems.hex_d7.hex_4c.Thm_Formalism_L2_Forms_reL_rfl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure HCrdP (X : Fields) (n : ℕ) [NeZero n] {cls : Type} (L : cls → Submodule (𝓞 X.E) (Fin n → X.E)) where
  n' : ℕ
  hn : n' = n
  J : Matrix (Fin n') (Fin n') X.E
  hJ : J = 1
  l0 : Submodule (𝓞 X.E) (Fin n' → X.E)
  hl0 : l0 = Formalism.L2.Forms.reL hn.symm (baseLb X.E n (∅ : Finset (Pl X.E)))
  lat : cls → Submodule (𝓞 X.E) (Fin n' → X.E)
  hlat : ∀ c, lat c = Formalism.L2.Forms.reL hn.symm (L c)
structure LevPackP {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (gp : Fin 2 → ℕ) (Lb : Submodule (𝓞 E) (Fin n → E)) {cls : Type} (stab : cls → Type)
    [∀ c, Group (stab c)] (lat : cls → Submodule (𝓞 E) (Fin n → E)) where
  Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin n) (E ⊗[F] v.adicCompletion F))
  Uloc_lev : ∀ v, Uloc v ≤ levelVL hc.sig J v Lb
  Uloc_hyp : ∀ v : HeightOneSpectrum (𝓞 F), ((gp 0 : 𝓞 F) ∉ v.asIdeal) → ((gp 1 : 𝓞 F) ∉ v.asIdeal) → Uloc v = levelVL hc.sig J v Lb
  Uloc_g : ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal → ∀ x : GL (Fin n) (E ⊗[F] v.adicCompletion F),
    (x ∈ levelVL hc.sig J v Lb ∧ ∀ y ∈ Formalism.L2.Herm.locL v Lb, ∃ z ∈ Formalism.L2.Herm.locL v Lb,
      (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y = (gp i : E ⊗[F] v.adicCompletion F) • z) → x ∈ Uloc v
  U : Subgroup (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
  U_eq : ∀ x, x ∈ U ↔ x ∈ UPts hc.sig J (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v
  cls : RecCls hc J Lb U stab lat
section Gen
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (s : DecoCl n (∅ : Finset (Pl X.E)) Pr.vGs Λ.grp → DecoSet X.E n (∅ : Finset (Pl X.E)) Pr.vGs)
def levPackP₁ (hS : DecoPtSurj hc n (∅ : Finset (Pl X.E)) Pr.vGs) (hs : ∀ c, decoCls n ∅ Pr.vGs Λ.grp (s c) = c) :
    LevPackP hc n (1 : Matrix (Fin n) (Fin n) X.E) Pr.g (baseLb X.E n (∅ : Finset (Pl X.E)))
      (fun c => MulAction.stabilizer (UF X.E n × Λ.grp) (s c)) (fun c => (s c).1.N) where
  Uloc := (tieLevP hc σ₀ Λ).Uloc
  Uloc_lev := (tieLevP hc σ₀ Λ).Uloc_lev
  Uloc_hyp := fun v h0 h1 => (tieLevP hc σ₀ Λ).Uloc_hyp v (fun hb => ((th_plUnder_vGs hc hPr v).1 hb).elim h0 h1)
    (fun h => absurd (by rwa [Nat.cast_one] at h) ((Ideal.ne_top_iff_one _).1 v.isPrime.ne_top))
  Uloc_g := fun i v hv x hx => by
    refine levLoc_of_princ hc n ∅ Pr.vGs Λ.grp v (Pr.g i) ?_ ?_ x hx.1 hx.2
    · rintro ⟨P, hP, _⟩
      exact absurd hP (Finset.notMem_empty P)
    · intro w _ hov
      have : (Pr.g i : 𝓞 X.F) ∈ w.asIdeal.comap (algebraMap (𝓞 X.F) (𝓞 X.E)) := hov ▸ hv
      rwa [Ideal.mem_comap, map_natCast] at this
  U := (tieLevP hc σ₀ Λ).U
  U_eq := (tieLevP hc σ₀ Λ).U_eq
  cls :=
    { y := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).y
      y_bij := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).y_bij
      y_lat := fun c x => by
        have h := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).y_lat c x
        rw [xp_L_eq_N] at h
        exact h
      stabI := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).stabI
      stabI_inj := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).stabI_inj
      stabI_range := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).stabI_range
      stabI_lat := fun c γ x => by
        have h := (recCls hc n ∅ Pr.vGs Λ.grp hS 1 s hs).stabI_lat c γ x
        rw [xp_L_eq_N] at h
        exact h }
def levPackP (hS : DecoPtSurj hc n (∅ : Finset (Pl X.E)) Pr.vGs) (hs : ∀ c, decoCls n ∅ Pr.vGs Λ.grp (s c) = c)
    (H : HCrdP X n fun c => (s c).1.N) :
    LevPackP hc H.n' H.J Pr.g H.l0 (fun c => MulAction.stabilizer (UF X.E n × Λ.grp) (s c)) H.lat := by
  obtain ⟨n', hn, J, rfl, l0, hl0, lat, hlat⟩ := H
  subst hn
  obtain rfl : l0 = baseLb X.E n' (∅ : Finset (Pl X.E)) := hl0.trans (Formalism.L2.Forms.reL_rfl _)
  obtain rfl : lat = fun c => (s c).1.N := funext fun c => (hlat c).trans (Formalism.L2.Forms.reL_rfl _)
  exact levPackP₁ hc hPr σ₀ Λ s hS hs
end Gen
section Repack
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {hc : CMData F E}
  {S : HSpace E} {gp : Fin 2 → ℕ} {Lb : Submodule (𝓞 E) (Fin S.rank → E)} {cls : Type} {stab : cls → Type}
  [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V}
def LevPackP.toStep (P : LevPackP hc S.rank S.gram gp Lb stab fun c => Formalism.L2.Herm.crdLat S (lat c)) :
    Formalism.L2.Herm.StepLevel0 hc S gp Lb where
  Uloc := P.Uloc
  Uloc_lev := P.Uloc_lev
  Uloc_hyp := P.Uloc_hyp
  Uloc_g := P.Uloc_g
  U := P.U
  U_eq := P.U_eq
def LevPackP.toCls (P : LevPackP hc S.rank S.gram gp Lb stab fun c => Formalism.L2.Herm.crdLat S (lat c)) :
    Formalism.L2.Herm.ClassTie hc S Lb P.toStep.U stab lat where
  y := P.cls.y
  y_bij := P.cls.y_bij
  y_lat := P.cls.y_lat
  stabI := P.cls.stabI
  stabI_inj := P.cls.stabI_inj
  stabI_range := fun c γ => P.cls.stabI_range c γ.1 γ.2
end Repack
end Formalism.L2.Col


