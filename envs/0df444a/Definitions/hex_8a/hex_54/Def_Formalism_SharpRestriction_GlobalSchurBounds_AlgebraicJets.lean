-- Prove2me | Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:59:23.610118+00:00
-- url     : https://prove2.me/theorems/8a54921d-23f5-4c5e-aacb-fa1dcbee9aca
-- title:
--   Algebraic Jets
-- statement:
--   Definitions and structural lemmas for Algebraic Jets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlgebraicJets.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
section Ent
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
def EntIn (i : ℕ) (S : Set ℂ) : Prop :=
  ∀ a, ∃ t : (M.lat (i + 1)).ι → ℂ, (∀ b, t b ∈ S) ∧
    C.K i (M.emb i ((M.lat i).b a)) = ∑ b, t b • M.emb (i + 1) ((M.lat (i + 1)).b b)
end Ent
def kRatTw (D : D7) (Tw : TwForms D) : Prop := ∀ u w, ∀ i < D.R.m, (Tw.fm u (D.what₂.muAt w)).KRat i
def LLKer (D : D7) (Tw : TwForms D) : Prop :=
  (∀ u, ∀ i < D.R.m, EntIn (D.fm u) i (Set.range D.what₂.embLL)) ∧
    ∀ u w, ∀ i < D.R.m, EntIn (Tw.fm u (D.what₂.muAt w)) i (Set.range D.what₂.embLL)
section Alg
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (O : GL3Theta.LiftObj D C)
def RegIn (i : ℕ) (S : Set ℂ) (f : C.Y i → ℂ) : Prop :=
  ∃ (n : D.what₂.Tau → ℕ) (Q : MvPolynomial (GL3Theta.FrV D (D.R.N i)) ℂ), (∀ α, MvPolynomial.coeff α Q ∈ S) ∧
    ∀ y, (∏ τ, C.de i y τ ^ n τ) * f y = GL3Theta.evFr D Q (O.frm i y)
def SrcTie (i : ℕ) (dg : D.what₂.Tau → ℕ) : Prop :=
  ∀ a c, ∃ Q : MvPolynomial (GL3Theta.FrV D (D.R.N i)) ℂ, (∀ α, MvPolynomial.coeff α Q ∈ Set.range D.what₂.embLL) ∧ GL3Columns.HomDeg D Q dg ∧
    C.sharp i (M.emb i ((M.lat i).b a) c) = fun y => GL3Theta.evFr D Q (O.frm i y)
def TgtTie (j : ℕ) : Prop :=
  ∀ F : IntermediateField ℚ ℂ, Set.range D.what₂.embLL ⊆ (F : Set ℂ) → ∀ φ ∈ M.Fi j, (∀ c, RegIn O j (F : Set ℂ) (φ c)) →
    ∃ t : (M.lat j).ι → ℂ, (∀ b, t b ∈ F) ∧ φ = ∑ b, t b • M.emb j ((M.lat j).b b)
def KFi (i : ℕ) : Prop := ∀ φ ∈ M.Fi i, C.K i φ ∈ M.Fi (i + 1)
def RhoAlg (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (i : ℕ) : Prop :=
  (∀ c, C.rhoDet i c ∈ Qbar) ∧ ∀ c', C.rhoDet' i c' ∈ Qbar
def Ties (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (i : ℕ) : Prop :=
  ∃ dg : D.what₂.Tau → ℕ,
    (∀ c c', GL3Theta.IsKer D (tor0 D cc δ) e O.S (O.lat i c).1 (O.lat (i + 1) c').1 (O.Th i c c')) ∧ GL3Columns.liftTieH D O i dg ∧
    RhoAlg C i ∧ SrcTie M O i dg ∧ TgtTie M O (i + 1) ∧ KFi M i
def StatementJetEntriesAlgebraic (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (i : ℕ) : Prop :=
  Crv D cc δ → t0Ex D → useAlg D → natTie D cc δ e → i < D.R.m → Ties M O cc δ e i → EntIn M i (Qbar : Set ℂ)
end Alg
def evF (D : D7) (F : IntermediateField ℚ ℂ) {N : ℕ} (f : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ) :
    MvPolynomial (GL3Theta.FrV D N) F →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap F ℂ) (fun k : GL3Theta.FrV D N => f k.1 k.2.1 k.2.2)
def polG (D : D7) (F : IntermediateField ℚ ℂ) {N N' : ℕ} (s : D.what₂.Tau → F) :
    MvPolynomial (GL3Theta.FrV D N) F →+* MvPolynomial (GL3Theta.Idx D N N') (MvPolynomial (GL3Theta.FrV D N') F) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (fun k : GL3Theta.FrV D N => ∑ b : Fin N',
    MvPolynomial.C (MvPolynomial.C (s k.1) * (if h : (k.2.2 : ℕ) < N' then MvPolynomial.X ((k.1, b, ⟨k.2.2, h⟩) : GL3Theta.FrV D N') else 0)) *
      MvPolynomial.X ((k.1, b, k.2.1) : GL3Theta.Idx D N N'))
def detP (D : D7) (F : IntermediateField ℚ ℂ) (N : ℕ) (τ : D.what₂.Tau) : MvPolynomial (GL3Theta.FrV D N) F :=
  Matrix.det (Matrix.of fun a b : Fin N => (MvPolynomial.X ((τ, a, b) : GL3Theta.FrV D N) : MvPolynomial (GL3Theta.FrV D N) F))
def entAlgAll (D : D7) (Tw : TwForms D) : Prop :=
  (∀ u, ∀ i < D.R.m, EntIn (D.fm u) i (Qbar : Set ℂ)) ∧ ∀ u w, ∀ i < D.R.m, EntIn (Tw.fm u (D.what₂.muAt w)) i (Qbar : Set ℂ)
def muFin (D : D7) : Prop := (Set.range D.what₂.muAt).Finite
def TiesMem (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) : Prop :=
  ∀ u, ∃ O : GL3Theta.LiftObj D (D.mem u).C, O.IsMem ∧ ∀ i < D.R.m, Ties (D.fm u) O cc δ e i
def TiesTw (D : D7) (Tw : TwForms D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) : Prop :=
  ∀ u w, ∃ O : GL3Theta.LiftObj D (D.chTw u (D.what₂.muAt w)), ∀ i < D.R.m, Ties (Tw.fm u (D.what₂.muAt w)) O cc δ e i
def kRatTwF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Tw : ∀ x (i : Fm.Ix x), TwForms (Fm.D x i)) : Prop :=
  ∀ x (i : Fm.Ix x), kRatTw (Fm.D x i) (Tw x i)
def LLKerF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Tw : ∀ x (i : Fm.Ix x), TwForms (Fm.D x i)) : Prop :=
  ∀ x (i : Fm.Ix x), LLKer (Fm.D x i) (Tw x i)
end Formalism.MainNotions.AlgebraicJets


