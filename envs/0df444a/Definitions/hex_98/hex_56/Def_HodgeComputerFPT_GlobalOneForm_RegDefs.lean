-- Prove2me | Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs
-- name    : HodgeComputerFPT_GlobalOneForm_RegDefs
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:43:12.970196+00:00
-- url     : https://prove2.me/theorems/9856c68a-7a1b-5b51-8e45-dc38a8cf2f5c
-- title:
--   HodgeComputer definitions: GlobalOneForm RegDefs
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegDefs` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_a1.hex_8d.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1API
import Definitions.hex_fe.hex_5e.Def_HodgeComputerFPT_GlobalOneForm_ProjMapAPI
import Definitions.hex_f1.hex_be.Def_HodgeComputerFPT_GlobalOneForm_ThetaAPI
import Definitions.hex_d4.hex_97.Def_HodgeComputerFPT_GlobalOneForm_GL4CertsAPI
import Definitions.hex_ac.hex_aa.Def_HodgeComputerFPT_PurityBadLocusAPI

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section FourPlusTwoRegDefs

lemma mem_deRham2_mu {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (c₁ c₂ c₃ : A) (dt ω₁ ω₂ ω₃ : KaehlerDifferential K A) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A);
    -(c₁ • (ι dt * ι ω₁)) - c₂ • (ι dt * ι ω₂) - c₃ • (ι dt * ι ω₃) ∈
      (LinearMap.range (ExteriorAlgebra.ι A (M := KaehlerDifferential K A))) ^ 2 := by
  intro ι
  have hprod : ∀ u v : KaehlerDifferential K A, ι u * ι v ∈ (LinearMap.range ι) ^ 2 := fun u v => by
    rw [pow_two]; exact Submodule.mul_mem_mul (LinearMap.mem_range_self ι u) (LinearMap.mem_range_self ι v)
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hprod _ _)))
    (Submodule.smul_mem _ _ (hprod _ _))) (Submodule.smul_mem _ _ (hprod _ _))

lemma isUnit_six_K : IsUnit (6 : K) :=
  (show (6 : K) ≠ 0 by norm_num).isUnit

lemma algHom_aeval_apply {R A B : Type*} {σ : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (v : σ → A)
    (p : MvPolynomial σ R) :
    f (MvPolynomial.aeval v p) = MvPolynomial.aeval (f ∘ v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | mul_X u i hu => simp [map_mul, hu]

lemma deRhamMap_comp_app {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) (x : HodgeComputer.CechDeRham.deRhamModule K A p) :
    HodgeComputer.CechDeRham.deRhamMap g p (HodgeComputer.CechDeRham.deRhamMap f p x) = HodgeComputer.CechDeRham.deRhamMap (g.comp f) p x := by
  rw [← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.deRhamMap_comp]

lemma kaehlerMap_comp_app {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (x : KaehlerDifferential K A) :
    HodgeComputer.CechDeRham.kaehlerMap g (HodgeComputer.CechDeRham.kaehlerMap f x) = HodgeComputer.CechDeRham.kaehlerMap (g.comp f) x := by
  rw [← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp]

lemma deRhamAlgMap_smul_app {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (a : A)
    (x : ExteriorAlgebra A (KaehlerDifferential K A)) :
    HodgeComputer.CechDeRham.deRhamAlgMap φ (a • x) = φ a • HodgeComputer.CechDeRham.deRhamAlgMap φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_algebraMap]

lemma dvr_cechDiff_apply {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : HodgeComputer.CechDeRham.cechObj sX V p q)
    (α : Fin (q + 2) → Fin m) :
    HodgeComputer.CechDeRham.cechDiff sX V p q c α =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        HodgeComputer.CechDeRham.deRhamSecRes sX (HodgeComputer.CechDeRham.opensInter_le_face V α k) p (c (α ∘ k.succAbove)) :=
  rfl

lemma dvr_secRes_comp_apply {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (h₁ : U ≤ V) (h₂ : V ≤ W) (x : HodgeComputer.CechDeRham.Sec sX W) :
    HodgeComputer.CechDeRham.secRes sX h₁ (HodgeComputer.CechDeRham.secRes sX h₂ x) = HodgeComputer.CechDeRham.secRes sX (h₁.trans h₂) x := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom x = _
  rw [← Functor.map_comp]; rfl

lemma dvr_secRes_secPullback {X' X : Scheme}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX') {U : X.Opens} {V₁ V₂ : X'.Opens}
    (hV : V₁ ≤ V₂) (h₂ : V₂ ≤ f ⁻¹ᵁ U) (x : HodgeComputer.CechDeRham.Sec sX U) :
    HodgeComputer.CechDeRham.secRes sX' hV (HodgeComputer.CechDeRham.secPullback hf h₂ x) =
      HodgeComputer.CechDeRham.secPullback hf (hV.trans h₂) x := by
  change (f.appLE U V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x = _
  rw [Scheme.Hom.appLE_map]; rfl

lemma dvr_secPullback_secRes {X' X : Scheme}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX') {U₁ U₂ : X.Opens} {V : X'.Opens}
    (hU : U₁ ≤ U₂) (h₁ : V ≤ f ⁻¹ᵁ U₁) (x : HodgeComputer.CechDeRham.Sec sX U₂) :
    HodgeComputer.CechDeRham.secPullback hf h₁ (HodgeComputer.CechDeRham.secRes sX hU x) =
      HodgeComputer.CechDeRham.secPullback hf (h₁.trans fun _ hx => hU hx) x := by
  change (X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V h₁).hom x = _
  rw [Scheme.Hom.map_appLE]; rfl

lemma deRham_smul_congr {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {a₁ a₂ : B} {f₁ f₂ : A →ₐ[K] B} {p : ℕ} {x : HodgeComputer.CechDeRham.deRhamModule K A p}
    (ha : a₁ = a₂) (hf : f₁ = f₂) :
    a₁ • HodgeComputer.CechDeRham.deRhamMap f₁ p x = a₂ • HodgeComputer.CechDeRham.deRhamMap f₂ p x := by
  subst ha; subst hf; rfl

lemma smul_eq_smul_of_eq {R M : Type*} [SMul R M] {a b : R} {x y : M}
    (h1 : a = b) (h2 : x = y) : a • x = b • y := by
  rw [h1, h2]

lemma dvr_secRes_refl {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (h : U ≤ U) (x : HodgeComputer.CechDeRham.Sec sX U) :
    HodgeComputer.CechDeRham.secRes sX h x = x := by
  change (X.presheaf.map (𝟙 (Opposite.op U))).hom x = x
  rw [CategoryTheory.Functor.map_id]; rfl

noncomputable def dvrDeRhamSmul {A : Type} [CommRing A] [Algebra K A] {p : ℕ}
    (a : A) (ω : HodgeComputer.CechDeRham.deRhamModule K A p) : HodgeComputer.CechDeRham.deRhamModule K A p := a • ω

noncomputable def dvrSecResEquiv {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hUV : U ≤ V) (hVU : V ≤ U) :
    HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] HodgeComputer.CechDeRham.Sec sX U :=
  AlgEquiv.ofAlgHom (HodgeComputer.CechDeRham.secRes sX hUV) (HodgeComputer.CechDeRham.secRes sX hVU)
    (AlgHom.ext fun x => (dvr_secRes_comp_apply sX hUV hVU x).trans (dvr_secRes_refl sX _ x))
    (AlgHom.ext fun x => (dvr_secRes_comp_apply sX hVU hUV x).trans (dvr_secRes_refl sX _ x))

noncomputable def dvrEvR1 {B : Type} [CommRing B] [Algebra LGamma B]
    (z : Fin 5 → B) (P : MvPolynomial (Fin 4) R1) : B :=
  MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (MvPolynomial.map r1ToLGamma P)

noncomputable def dvrDQ {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : Fin 5 → B :=
  fun s => Fin.lastCases 0 (fun k => dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) Q2_R1))) s

noncomputable def dvrDh {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : Fin 5 → B :=
  fun s => Fin.lastCases 0 (fun k => dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) h_R1))) s

noncomputable def dvrDq {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : Fin 5 → B :=
  fun s => Fin.lastCases 1 (fun k => dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) Q1_R1))) s

lemma dvrDQ_castSucc {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) (k : Fin 4) :
    dvrDQ M z k.castSucc = dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) Q2_R1)) := by
  dsimp only [dvrDQ]; exact Fin.lastCases_castSucc k

lemma dvrDh_castSucc {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) (k : Fin 4) :
    dvrDh M z k.castSucc = dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) h_R1)) := by
  dsimp only [dvrDh]; exact Fin.lastCases_castSucc k

lemma dvrDq_castSucc {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) (k : Fin 4) :
    dvrDq M z k.castSucc = dvrEvR1 z (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) Q1_R1)) := by
  dsimp only [dvrDq]; exact Fin.lastCases_castSucc k

lemma dvrDQ_last {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : dvrDQ M z (Fin.last 4) = 0 := by
  dsimp only [dvrDQ]; exact Fin.lastCases_last

lemma dvrDh_last {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : dvrDh M z (Fin.last 4) = 0 := by
  dsimp only [dvrDh]; exact Fin.lastCases_last

lemma dvrDq_last {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : dvrDq M z (Fin.last 4) = 1 := by
  dsimp only [dvrDq]; exact Fin.lastCases_last

noncomputable def dvrDtQ {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : B :=
  dvrEvR1 z (derMvPoly derR1 (linChangeHom (M.map (algebraMap K R1)) Q2_R1))

noncomputable def dvrDth {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : B :=
  dvrEvR1 z (derMvPoly derR1 (linChangeHom (M.map (algebraMap K R1)) h_R1))

noncomputable def dvrDtq {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : B :=
  dvrEvR1 z (derMvPoly derR1 (linChangeHom (M.map (algebraMap K R1)) Q1_R1))

noncomputable def dvrRVal {B : Type} [CommRing B] [Algebra K B]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → B) : B :=
  MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2)) * z 4

noncomputable def dvrBVec {B : Type} [CommRing B] [Algebra LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K) (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (row : Fin 4) (z : Fin 5 → B) : Fin 5 → B := fun k =>
  MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' row 2) *
    (dvrDtQ M z * dvrDh M z k - dvrDth M z * dvrDQ M z k) +
  MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' row 3) *
    (dvrDth M z * dvrDq M z k - dvrDtq M z * dvrDh M z k)

noncomputable def dvrMu0 {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B]
    (z : Fin 5 → B) (c23 c31 c12 : B) : HodgeComputer.CechDeRham.deRhamModule K B 2 :=
  let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
  let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
  ⟨-(c23 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 1))) -
    c31 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 2)) -
    c12 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 3)),
   mem_deRham2_mu c23 c31 c12 dt (ω 1) (ω 2) (ω 3)⟩

noncomputable def dvrMu1 {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B]
    (z : Fin 5 → B) (c23 c30 c02 : B) : HodgeComputer.CechDeRham.deRhamModule K B 2 :=
  let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
  let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
  ⟨-(c23 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 0))) -
    c30 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 2)) -
    c02 • (ExteriorAlgebra.ι B dt * ExteriorAlgebra.ι B (ω 3)),
   mem_deRham2_mu c23 c30 c02 dt (ω 0) (ω 2) (ω 3)⟩

/-- Bundled Part 4B-2 shared algebraic/polynomial prep identities. -/
structure RegPrepBundle : Prop where
  eval2_homog_monic_deg : ∀ {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (a b : S) {m : ℕ} {H : MvPolynomial (Fin 4) R} (_hH : H.IsHomogeneous m)
    {idx : Fin 2}
    (_hno : ∀ e ∈ H.support, e (if idx = 0 then (3 : Fin 4) else 2) = 0)
    (_hmon : H.coeff (Finsupp.single (if idx = 0 then (2 : Fin 4) else 3) m) = 1),
    let v : Fin 4 → Polynomial S :=
      if idx = 0 then ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0]
      else ![Polynomial.C a, Polynomial.C b, 0, Polynomial.X]
    let p : Polynomial S := MvPolynomial.eval₂ (Polynomial.C.comp φ) v H
    p.Monic ∧ p.natDegree = m
  normContact_linChange_identities : ∀ {A : Type} [CommRing A] [Algebra K A]
    [Algebra LGamma A] [IsScalarTower K LGamma A]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → A)
    (_hQ2z : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hhz : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))),
    let MR1 := M.map (algebraMap K R1)
    let _ML := M.map (algebraMap K LGamma)
    let H' := linChangeHom M FptSymbols.genericH
    let Q1' := linChangeHom MR1 Q1_R1
    let Q2' := linChangeHom MR1 Q2_R1
    let g2' := linChangeHom MR1 g2_R1
    let A' := linChangeHom MR1 A_R1
    let B' := linChangeHom MR1 B_R1
    let h' := linChangeHom MR1 h_R1
    let zbase : Fin 4 → A := fun j => z j.castSucc
    let ev : MvPolynomial (Fin 4) R1 → A := fun P => MvPolynomial.aeval zbase (MvPolynomial.map r1ToLGamma P)
    z 4 ^ 3 + MvPolynomial.aeval zbase H' = 0 ∧
    ev g2' * ev (derMvPoly derR1 Q2') + (ev A' - ev B') * ev (derMvPoly derR1 h') +
      (3 * ev Q1' ^ 2) * ev (derMvPoly derR1 Q1') = 0 ∧
    (∀ k : Fin 4, MvPolynomial.aeval zbase (MvPolynomial.pderiv k H') =
      ev g2' * ev (MvPolynomial.pderiv k Q2') + (ev A' - ev B') * ev (MvPolynomial.pderiv k h') +
      (3 * ev Q1' ^ 2) * ev (MvPolynomial.pderiv k Q1')) ∧
    3 * z 4 ^ 2 = 3 * ev Q1' ^ 2
  dvr_ML_comp : ∀ (M : Matrix (Fin 4) (Fin 4) K),
    (M.map (algebraMap K R1)).map r1ToLGamma = M.map (algebraMap K LGamma)
  dvr_Q2_R1_map : ∀ (M : Matrix (Fin 4) (Fin 4) K),
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q2_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) Q2_L
  dvr_h_R1_map : ∀ (M : Matrix (Fin 4) (Fin 4) K),
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) h_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) h_L
  dvr_Q1_R1_map : ∀ (M : Matrix (Fin 4) (Fin 4) K),
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q1_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)
  dvr_Art_map : ∀ (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4),
    let ML := M.map (algebraMap K LGamma)
    linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)) =
      match j with
      | 0 => linChangeHom ML Q2_L
      | 1 => linChangeHom ML h_L
      | 2 => (3 : LGamma) • (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) ^ 2
      | 3 => MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) g2_R1)

end FourPlusTwoRegDefs

end FptGlobalOneForm


