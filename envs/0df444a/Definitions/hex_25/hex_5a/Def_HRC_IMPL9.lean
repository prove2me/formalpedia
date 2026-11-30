-- Prove2me | Definitions.hex_25.hex_5a.Def_HRC_IMPL9
-- name    : HRC_IMPL9
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:01:22.652378+00:00
-- url     : https://prove2.me/theorems/255aeb38-417b-5d20-af0b-b325cecbffbe
-- title:
--   Hypergraph recovery library, part IMPL9 (IMPL)
-- statement:
--   Part `HRC_IMPL9` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.TOPC.Hyp`: IMPL-TOPC / Hyp — component certificate hypotheses (targets for IMPL-FC)
--
--   - `Solutions.IMPL.FC.Shape`: IMPL-FC / Shape — size classes in `(n, r, k)` valid for ALL parameter values
--
--   - `Solutions.IMPL.FC.Hyp`: IMPL-FC / Hyp — certificates owned by other forks, stated as hypotheses
--
--   - `Solutions.IMPL.FC.Glue`: IMPL-FC / Glue — the `SC` calculus (Φ-shape certificates with hidden constants) and list helpers
--
--   - `Solutions.IMPL.AGM.Dec`: IMPL-AGM / Dec — certificates for the sampler decoder and component queries
--
--   - `Solutions.IMPL.AGM.Query`: IMPL-AGM / Query — certificates for `sampDecodeN`, `repDecodeN`, `compQueryN` (compositional form)
--
--   - `Solutions.IMPL.AGM.Bor1`: IMPL-AGM / Bor1 — certificates for the Borůvka primitives `labOf`, `relabel`, `addEdge`, `parts`
--
--   - `Solutions.IMPL.AGM.Bor2`: IMPL-AGM / Bor2 — certificate for one Borůvka phase (compositional form)
--
--   - `Solutions.IMPL.AGM.Forest`: IMPL-AGM / Forest — **certificate of the residue forest decoder `forestDecodeN`**
--
--   - `Solutions.IMPL.FC.FinA`: IMPL-FC / FinA — first-order (residue) form of FIN's `finComp` and CORE's `finDecF`
--
--   - `Solutions.IMPL.AGM.Meas`: IMPL-AGM / Meas — certificates for the linear sketch: `measN`, `incN`, single register entries
--
--   - `Solutions.IMPL.AGM.Regs`: IMPL-AGM / Regs — fragment functionals, vertex registers, seed cutting
--
--   - `Solutions.IMPL.AGM.VRegs`: IMPL-AGM / VRegs — certificate for all registers of a vertex, `vertexRegsN` (compositional form)
--
--   It builds on the parts `HRC_CORE5`, `HRC_IMPL6`, `HRC_IMPL8`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_6b.hex_8d.Def_HRC_CORE5
import Definitions.hex_55.hex_3a.Def_HRC_IMPL6
import Definitions.hex_79.hex_75.Def_HRC_IMPL8

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (encPair encList encBool encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
def ΦS (C c n r k : ℕ) : ℕ :=
  C * ((n + 1) * (r + 1) * (k + 1)) * (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ c
abbrev encNI : ℕ × ℕ × ℕ ↪ List Bool := encPair tNat (encPair tNat tNat)
abbrev encMI : ℕ × ℕ × ℕ × List Bool ↪ List Bool := encPair tNat (encPair tNat (encPair tNat tBits))
abbrev encGI : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tBits (encPair tNat (encList tNat)))))
abbrev encDI : ℕ × ℕ × ℕ × List Bool × List ℕ ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tBits (encList tNat))))
def HypN (Co : CoreSk) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2) (fun a => Co.N a.1 a.2.1 a.2.2)
    encNI tNat
def HypMd (Co : CoreSk) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)
def HypG (Co : CoreSk) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat
def HypDec (Co : CoreSk) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => Co.dec a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDI tBits
def CompCerts (Co : CoreSk) : Prop := HypN Co ∧ HypMd Co ∧ HypG Co ∧ HypDec Co
def CoreNCert : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2)
    (fun a => CORE.coreN a.1 a.2.1 a.2.2) encNI tNat
def CoreMdCert : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => CORE.coreMd a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)
def CoreGCert : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => CORE.coreG a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat
def DecCoreCert : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => CORE.decCore a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDI tBits
theorem compCerts_core (hN : CoreNCert) (hM : CoreMdCert) (hG : CoreGCert) (hD : DecCoreCert) :
    CompCerts coreSk := ⟨hN, hM, hG, hD⟩
theorem shape_of_le {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {Φ : α → ℕ} (par : α → ℕ × ℕ × ℕ) (C c : ℕ) (h : CS Φ f encIn encOut)
    (hΦ : ∀ a, Φ a ≤ ΦS C c (par a).1 (par a).2.1 (par a).2.2 + C * (encIn a).length) :
    CS (fun a => ΦS C c (par a).1 (par a).2.1 (par a).2.2) f encIn encOut :=
  h.mono ⟨C + 1, fun a => by have := hΦ a; nlinarith⟩
theorem ΦS_mono {C C' c c' : ℕ} (hC : C ≤ C') (hc : c ≤ c') (n r k : ℕ) :
    ΦS C c n r k ≤ ΦS C' c' n r k := by
  unfold ΦS
  have h1 : (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ c ≤
      (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ c' := Nat.pow_le_pow_right (by omega) hc
  have h2 : C * ((n + 1) * (r + 1) * (k + 1)) ≤ C' * ((n + 1) * (r + 1) * (k + 1)) :=
    Nat.mul_le_mul_right _ hC
  exact Nat.mul_le_mul h2 h1
theorem compCerts_common {Co : CoreSk} (h : CompCerts Co) : ∃ C c : ℕ,
    CS (fun a : ℕ × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2) (fun a => Co.N a.1 a.2.1 a.2.2) encNI tNat ∧
    CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat) ∧
    CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat ∧
    CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.dec a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDI tBits := by
  obtain ⟨⟨C₁, c₁, h₁⟩, ⟨C₂, c₂, h₂⟩, ⟨C₃, c₃, h₃⟩, ⟨C₄, c₄, h₄⟩⟩ := h
  set C := C₁ + C₂ + C₃ + C₄
  set c := c₁ + c₂ + c₃ + c₄
  have hm : ∀ {C' c' : ℕ}, C' ≤ C → c' ≤ c → ∀ n r k x, ΦS C' c' n r k ≤ 1 * (ΦS C c n r k + x + 1) :=
    fun hC hc n r k x => by have := ΦS_mono hC hc n r k; omega
  exact ⟨C, c, h₁.mono ⟨1, fun a => hm (by omega) (by omega) _ _ _ _⟩,
    h₂.mono ⟨1, fun a => hm (by omega) (by omega) _ _ _ _⟩,
    h₃.mono ⟨1, fun a => hm (by omega) (by omega) _ _ _ _⟩,
    h₄.mono ⟨1, fun a => hm (by omega) (by omega) _ _ _ _⟩⟩
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.IMPL.TOPC
def Mn (n r k : ℕ) : ℕ := (n + 1) * (r + 1) * (k + 1)
def lg (n r k : ℕ) : ℕ := Nat.size (Mn n r k) + 1
theorem ΦS_eq (C c n r k : ℕ) : ΦS C c n r k = C * Mn n r k * lg n r k ^ c := rfl
theorem one_le_Mn (n r k : ℕ) : 1 ≤ Mn n r k := by
  unfold Mn; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
theorem one_le_lg (n r k : ℕ) : 1 ≤ lg n r k := by unfold lg; omega
theorem n_le_Mn (n r k : ℕ) : n + 1 ≤ Mn n r k := by
  unfold Mn
  calc n + 1 = (n + 1) * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
theorem r_le_Mn (n r k : ℕ) : r + 1 ≤ Mn n r k := by
  unfold Mn
  calc r + 1 = 1 * (r + 1) * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
theorem k_le_Mn (n r k : ℕ) : k + 1 ≤ Mn n r k := by
  unfold Mn
  calc k + 1 = 1 * 1 * (k + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
theorem one_le_pow_lg (n r k a : ℕ) : 1 ≤ lg n r k ^ a := Nat.one_le_pow _ _ (one_le_lg n r k)
theorem one_le_pow_Mn (n r k a : ℕ) : 1 ≤ Mn n r k ^ a := Nat.one_le_pow _ _ (one_le_Mn n r k)
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_pow_le (a e : ℕ) : Nat.size (a ^ e) ≤ e * Nat.size a + 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; exact (size_mul_le _ _).trans (by rw [Nat.succ_mul]; omega)
theorem size_le_self (a : ℕ) : Nat.size a ≤ a := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self
theorem size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h
theorem log_le_size (a : ℕ) : Nat.log 2 a ≤ Nat.size a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have h1 := Nat.lt_size_self a
    have h2 : Nat.log 2 a < Nat.size a := Nat.log_lt_of_lt_pow (by omega) h1
    omega
theorem bits_length_eq_size (a : ℕ) : a.bits.length = Nat.size a := by rw [Nat.size_eq_bits_len]
def Lg (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ A a : ℕ, ∀ n r k, f n r k ≤ A * lg n r k ^ a
def Pl (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ A a : ℕ, ∀ n r k, f n r k ≤ A * Mn n r k * lg n r k ^ a
def Pp (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ A a : ℕ, ∀ n r k, f n r k ≤ A * Mn n r k ^ a
section Lg
variable {f g : ℕ → ℕ → ℕ → ℕ}
theorem Lg.mono (hg : Lg g) (h : ∀ n r k, f n r k ≤ g n r k) : Lg f :=
  let ⟨A, a, hA⟩ := hg; ⟨A, a, fun n r k => (h n r k).trans (hA n r k)⟩
theorem Lg.const (c : ℕ) : Lg (fun _ _ _ => c) := ⟨c, 0, fun _ _ _ => by simp⟩
theorem Lg.unit : Lg lg := ⟨1, 1, fun _ _ _ => by simp⟩
theorem Lg.add (hf : Lg f) (hg : Lg g) : Lg (fun n r k => f n r k + g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A + B, a + b, fun n r k => ?_⟩
  dsimp only
  have h1 : lg n r k ^ a ≤ lg n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_lg _ _ _) (by omega)
  have h2 : lg n r k ^ b ≤ lg n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_lg _ _ _) (by omega)
  have := hA n r k; have := hB n r k
  have h3 := Nat.mul_le_mul_left A h1
  have h4 := Nat.mul_le_mul_left B h2
  rw [Nat.add_mul]; omega
theorem Lg.mul (hf : Lg f) (hg : Lg g) : Lg (fun n r k => f n r k * g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A * B, a + b, fun n r k => ?_⟩
  dsimp only
  calc f n r k * g n r k ≤ (A * lg n r k ^ a) * (B * lg n r k ^ b) :=
        Nat.mul_le_mul (hA n r k) (hB n r k)
    _ = A * B * lg n r k ^ (a + b) := by rw [pow_add]; ring
theorem Lg.pow (hf : Lg f) (c : ℕ) : Lg (fun n r k => f n r k ^ c) := by
  induction c with
  | zero => exact (Lg.const 1).mono fun _ _ _ => by simp
  | succ c ih => exact (ih.mul hf).mono fun _ _ _ => by rw [pow_succ]
end Lg
section Pl
variable {f g : ℕ → ℕ → ℕ → ℕ}
theorem Pl.mono (hg : Pl g) (h : ∀ n r k, f n r k ≤ g n r k) : Pl f :=
  let ⟨A, a, hA⟩ := hg; ⟨A, a, fun n r k => (h n r k).trans (hA n r k)⟩
theorem Pl.unit : Pl Mn := ⟨1, 0, fun _ _ _ => by simp⟩
theorem Pl.of_Lg (hf : Lg f) : Pl f := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨A, a, fun n r k => (hA n r k).trans ?_⟩
  have := one_le_Mn n r k
  calc A * lg n r k ^ a = A * 1 * lg n r k ^ a := by ring
    _ ≤ A * Mn n r k * lg n r k ^ a := Nat.mul_le_mul (Nat.mul_le_mul le_rfl this) le_rfl
theorem Pl.add (hf : Pl f) (hg : Pl g) : Pl (fun n r k => f n r k + g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A + B, a + b, fun n r k => ?_⟩
  dsimp only
  have h1 : lg n r k ^ a ≤ lg n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_lg _ _ _) (by omega)
  have h2 : lg n r k ^ b ≤ lg n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_lg _ _ _) (by omega)
  have := hA n r k; have := hB n r k
  have h3 := Nat.mul_le_mul_left (A * Mn n r k) h1
  have h4 := Nat.mul_le_mul_left (B * Mn n r k) h2
  have e : (A + B) * Mn n r k * lg n r k ^ (a + b) =
      A * Mn n r k * lg n r k ^ (a + b) + B * Mn n r k * lg n r k ^ (a + b) := by ring
  rw [e]; omega
theorem Pl.mul_Lg (hf : Pl f) (hg : Lg g) : Pl (fun n r k => f n r k * g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A * B, a + b, fun n r k => ?_⟩
  dsimp only
  calc f n r k * g n r k ≤ (A * Mn n r k * lg n r k ^ a) * (B * lg n r k ^ b) :=
        Nat.mul_le_mul (hA n r k) (hB n r k)
    _ = A * B * Mn n r k * lg n r k ^ (a + b) := by rw [pow_add]; ring
theorem Lg.mul_Pl (hf : Lg f) (hg : Pl g) : Pl (fun n r k => f n r k * g n r k) :=
  (hg.mul_Lg hf).mono fun _ _ _ => le_of_eq (Nat.mul_comm _ _)
theorem Pl.const (c : ℕ) : Pl (fun _ _ _ => c) := Pl.of_Lg (Lg.const c)
theorem Pl.n : Pl (fun n _ _ => n) := Pl.unit.mono fun n r k => by have := n_le_Mn n r k; omega
theorem Pl.r : Pl (fun _ r _ => r) := Pl.unit.mono fun n r k => by have := r_le_Mn n r k; omega
theorem Pl.k : Pl (fun _ _ k => k) := Pl.unit.mono fun n r k => by have := k_le_Mn n r k; omega
theorem Pl.toΦS (hf : Pl f) : ∃ C c : ℕ, ∀ n r k, f n r k ≤ ΦS C c n r k := by
  obtain ⟨A, a, hA⟩ := hf
  exact ⟨A, a, fun n r k => (hA n r k).trans (le_of_eq (ΦS_eq A a n r k).symm)⟩
theorem ΦS_Pl (C c : ℕ) : Pl (fun n r k => ΦS C c n r k) :=
  ⟨C, c, fun n r k => le_of_eq (ΦS_eq C c n r k)⟩
end Pl
section Pp
variable {f g : ℕ → ℕ → ℕ → ℕ}
theorem Pp.mono (hg : Pp g) (h : ∀ n r k, f n r k ≤ g n r k) : Pp f :=
  let ⟨A, a, hA⟩ := hg; ⟨A, a, fun n r k => (h n r k).trans (hA n r k)⟩
theorem Pp.const (c : ℕ) : Pp (fun _ _ _ => c) := ⟨c, 0, fun _ _ _ => by simp⟩
theorem Pp.unit : Pp Mn := ⟨1, 1, fun _ _ _ => by simp⟩
theorem Pp.add (hf : Pp f) (hg : Pp g) : Pp (fun n r k => f n r k + g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A + B, a + b, fun n r k => ?_⟩
  dsimp only
  have h1 : Mn n r k ^ a ≤ Mn n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_Mn _ _ _) (by omega)
  have h2 : Mn n r k ^ b ≤ Mn n r k ^ (a + b) := Nat.pow_le_pow_right (one_le_Mn _ _ _) (by omega)
  have := hA n r k; have := hB n r k
  have h3 := Nat.mul_le_mul_left A h1
  have h4 := Nat.mul_le_mul_left B h2
  rw [Nat.add_mul]; omega
theorem Pp.mul (hf : Pp f) (hg : Pp g) : Pp (fun n r k => f n r k * g n r k) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A * B, a + b, fun n r k => ?_⟩
  dsimp only
  calc f n r k * g n r k ≤ (A * Mn n r k ^ a) * (B * Mn n r k ^ b) :=
        Nat.mul_le_mul (hA n r k) (hB n r k)
    _ = A * B * Mn n r k ^ (a + b) := by rw [pow_add]; ring
theorem Pp.pow (hf : Pp f) (c : ℕ) : Pp (fun n r k => f n r k ^ c) := by
  induction c with
  | zero => exact (Pp.const 1).mono fun _ _ _ => by simp
  | succ c ih => exact (ih.mul hf).mono fun _ _ _ => by rw [pow_succ]
theorem Pp.of_Pl (hf : Pl f) : Pp f := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨A * 2 ^ a, a + 1, fun n r k => (hA n r k).trans ?_⟩
  have h1 : lg n r k ≤ 2 * Mn n r k := by
    unfold lg; have := size_le_self (Mn n r k); have := one_le_Mn n r k; omega
  calc A * Mn n r k * lg n r k ^ a ≤ A * Mn n r k * (2 * Mn n r k) ^ a :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h1 _)
    _ = A * 2 ^ a * Mn n r k ^ (a + 1) := by rw [mul_pow, pow_succ]; ring
theorem Pp.n : Pp (fun n _ _ => n) := Pp.of_Pl Pl.n
theorem Pp.r : Pp (fun _ r _ => r) := Pp.of_Pl Pl.r
theorem Pp.k : Pp (fun _ _ k => k) := Pp.of_Pl Pl.k
theorem Pp.size (hf : Pp f) : Lg (fun n r k => Nat.size (f n r k)) := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨Nat.size A + a + 1, 1, fun n r k => ?_⟩
  dsimp only
  have h1 := size_mono (hA n r k)
  have h2 := size_mul_le A (Mn n r k ^ a)
  have h3 := size_pow_le (Mn n r k) a
  have h4 : a * Nat.size (Mn n r k) ≤ a * lg n r k := Nat.mul_le_mul_left _ (by unfold lg; omega)
  have h5 : Nat.size A ≤ Nat.size A * lg n r k := Nat.le_mul_of_pos_right _ (one_le_lg n r k)
  have h6 := one_le_lg n r k
  have e : (Nat.size A + a + 1) * lg n r k ^ 1 =
      Nat.size A * lg n r k + a * lg n r k + lg n r k := by ring
  rw [e]; omega
theorem Pp.log (hf : Pp f) : Lg (fun n r k => Nat.log 2 (f n r k)) :=
  hf.size.mono fun n r k => log_le_size _
end Pp
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
def CertN (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2) (fun a => f a.1 a.2.1 a.2.2) encNI tNat
def CertMd (f : ℕ → ℕ → ℕ → List Bool → List ℕ) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)
def CertG (f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat
def CertR {β : Type} (encOut : β ↪ List Bool) (f : ℕ → ℕ → ℕ → List Bool → β) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2) encMI encOut
def CertD {β : Type} (encOut : β ↪ List Bool) (f : ℕ → ℕ → ℕ → List Bool → List ℕ → β) : Prop :=
  ∃ C c : ℕ, CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDI encOut
def HCacheN : Prop := CertN fun n r k => (CORE.cacheComp n r k).N
def HCacheMd : Prop := CertMd fun n r k => (CORE.cacheComp n r k).md
def HCacheG : Prop := CertG fun n r k => (CORE.cacheComp n r k).g
structure CacheDecH : Type 1 where
  CD : Type
  encCD : CD ↪ List Bool
  dflt : CD
  cdec : ℕ × ℕ × ℕ × List Bool × List ℕ → Option CD
  P0 : CD → List ℕ
  cnt : CD → List (List ℕ) → ℕ → ℕ → ℕ
  cs : CD × ℕ × ℕ × ℕ → List ℕ → List (List ℕ) → Option (List ℕ)
  szC : CD → ℕ
  C : ℕ
  c : ℕ
  dec_cs : CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1) cdec encDI
    (encOption encCD)
  P0_pl : PL szC P0 encCD eNL
  cnt_pl : PL (fun q : CD × List (List ℕ) × ℕ × ℕ => szC q.1) (fun q => cnt q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encCD (encPair eDL (encPair tNat tNat))) tNat
  cs_pl : PL (fun q : (CD × ℕ × ℕ × ℕ) × List ℕ × List (List ℕ) =>
      szC q.1.1 + ΦS C c q.1.2.1 q.1.2.2.1 q.1.2.2.2) (fun q => cs q.1 q.2.1 q.2.2)
    (encPair (encPair encCD (encPair tNat (encPair tNat tNat))) (encPair eNL eDL)) (encOption eNL)
  cs_out : ∀ y P D e, cs y P D = some e → e.length = y.2.2.1 ∧ ∀ v ∈ e, v < y.2.1
  szC_le : ∀ a cd, cdec a = some cd →
    szC cd + (P0 cd).length * ((maxL (P0 cd)).bits.length + 1) ≤
      ΦS C c a.1 a.2.1 a.2.2.1 + C * (encDI a).length
  dflt_le : szC dflt + (P0 dflt).length * ((maxL (P0 dflt)).bits.length + 1) ≤ C
  sem_isSome : ∀ n r k ρ v, ((CORE.cacheComp n r k).dec ρ v).isSome = (cdec (n, r, k, ρ, v)).isSome
  sem : ∀ n r k ρ v I cd, (CORE.cacheComp n r k).dec ρ v = some I → cdec (n, r, k, ρ, v) = some cd →
    I.cnt = cnt cd ∧ I.P0 = P0 cd ∧ ALG.complStep n r k I = cs (cd, n, r, k)
def HOrcN : Prop := CertN fun n r k => ORC.orcCoins n r k (CORE.coreTq n k)
def HOrcMd : Prop := CertMd fun n r k => ORC.orcMd n r k (CORE.coreTq n k)
def HOrcG : Prop := CertG fun n r k => ORC.orcG n r k (CORE.coreTq n k)
abbrev encOQ : (ℕ × ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) × List ℕ ↪ List Bool :=
  encPair encDI (encPair eDL eNL)
def HOrcQ : Prop :=
  ∃ C c : ℕ, CS (fun q : (ℕ × ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) × List ℕ =>
      ΦS C c q.1.1 q.1.2.1 q.1.2.2.1)
    (fun q => ORC.orcQuery q.1.1 q.1.2.1 q.1.2.2.1 (CORE.coreTq q.1.1 q.1.2.2.1) q.1.2.2.2.1
      q.1.2.2.2.2 q.2.1 q.2.2) encOQ (encOption eDL)
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair
  length_le_length_encList)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
variable {α β γ δ : Type}
def ΦT (C c : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := ΦS C c t.1 t.2.1 t.2.2
theorem ΦT_mono {C C' c c' : ℕ} (hC : C ≤ C') (hc : c ≤ c') (t : ℕ × ℕ × ℕ) :
    ΦT C c t ≤ ΦT C' c' t := ΦS_mono hC hc _ _ _
def SC (par : α → ℕ × ℕ × ℕ) (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ C c : ℕ, CS (fun a => ΦT C c (par a)) f encIn encOut
variable {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool}
theorem CS.liftT {f : α → β} {encOut : β ↪ List Bool} {C c C' c' : ℕ}
    (h : CS (fun a => ΦT C c (par a)) f encIn encOut) (hC : C ≤ C') (hc : c ≤ c') :
    CS (fun a => ΦT C' c' (par a)) f encIn encOut :=
  h.mono ⟨1, fun a => by have := ΦT_mono hC hc (par a); dsimp only; omega⟩
theorem SC.of_CS {Φ : α → ℕ} {f : α → β} {encOut : β ↪ List Bool} (h : CS Φ f encIn encOut)
    (hΦ : ∃ C c : ℕ, ∀ a, Φ a ≤ ΦT C c (par a) + C * (encIn a).length) : SC par f encIn encOut := by
  obtain ⟨C, c, hC⟩ := hΦ
  exact ⟨C, c, h.mono ⟨C + 1, fun a => by have := hC a; dsimp only; nlinarith⟩⟩
theorem SC.toCS {f : α → β} {encOut : β ↪ List Bool} (h : SC par f encIn encOut) :
    ∃ C c : ℕ, CS (fun a => ΦT C c (par a)) f encIn encOut := h
theorem SC.of_LS {f : α → β} {encOut : β ↪ List Bool} (h : LS f encIn encOut) :
    SC par f encIn encOut := ⟨0, 0, CS.of_LS h⟩
theorem SC.const {encOut : β ↪ List Bool} (b : β) : SC par (fun _ => b) encIn encOut :=
  SC.of_LS (LS.const b)
theorem SC.id : SC par (fun a => a) encIn encIn := SC.of_LS LS.id
theorem SC.congr {f g : α → β} {encOut : β ↪ List Bool} (h : SC par f encIn encOut)
    (e : ∀ a, f a = g a) : SC par g encIn encOut :=
  let ⟨C, c, h⟩ := h; ⟨C, c, h.congr e⟩
theorem SC.prod {f : α → β} {g : α → γ} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool}
    (hf : SC par f encIn e₁) (hg : SC par g encIn e₂) :
    SC par (fun a => (f a, g a)) encIn (encPair e₁ e₂) := by
  obtain ⟨C₁, c₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, h₂⟩ := hg
  exact ⟨C₁ + C₂, c₁ + c₂, CS.prod (CS.liftT h₁ (by omega) (by omega))
    (CS.liftT h₂ (by omega) (by omega))⟩
theorem SC.ite {b : α → Bool} {f g : α → β} {encOut : β ↪ List Bool}
    (hb : SC par b encIn encBool) (hf : SC par f encIn encOut) (hg : SC par g encIn encOut) :
    SC par (fun a => if b a then f a else g a) encIn encOut := by
  obtain ⟨C₀, c₀, h₀⟩ := hb
  obtain ⟨C₁, c₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, h₂⟩ := hg
  exact ⟨C₀ + C₁ + C₂, c₀ + c₁ + c₂, CS.ite (CS.liftT h₀ (by omega) (by omega))
    (CS.liftT h₁ (by omega) (by omega)) (CS.liftT h₂ (by omega) (by omega))⟩
theorem SC.ls {f : β → γ} {g : α → β} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    (hf : LS f encMid encOut) (hg : SC par g encIn encMid) : SC par (fun a => f (g a)) encIn encOut :=
  let ⟨C, c, h⟩ := hg; ⟨C, c, LS.compCS hf h⟩
theorem SC.ls₂ {f : β × γ → δ} {g₁ : α → β} {g₂ : α → γ} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool}
    {encOut : δ ↪ List Bool} (hf : LS f (encPair e₁ e₂) encOut) (h₁ : SC par g₁ encIn e₁)
    (h₂ : SC par g₂ encIn e₂) : SC par (fun a => f (g₁ a, g₂ a)) encIn encOut :=
  SC.ls hf (h₁.prod h₂)
theorem SC.fst' {f : α → β × γ} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool}
    (h : SC par f encIn (encPair e₁ e₂)) : SC par (fun a => (f a).1) encIn e₁ := SC.ls LS.fst h
theorem SC.snd' {f : α → β × γ} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool}
    (h : SC par f encIn (encPair e₁ e₂)) : SC par (fun a => (f a).2) encIn e₂ := SC.ls LS.snd h
theorem SC.compCS {Φ : β → ℕ} {f : β → γ} {g : α → β} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : CS Φ f encMid encOut) (hg : SC par g encIn encMid)
    (hΦ : ∃ C c : ℕ, ∀ a, Φ (g a) ≤ ΦT C c (par a) + C * (encIn a).length) :
    SC par (fun a => f (g a)) encIn encOut := by
  obtain ⟨C₁, c₁, h₁⟩ := hg
  obtain ⟨C₂, c₂, h₂⟩ := hΦ
  refine ⟨C₁ + C₂, c₁ + c₂, CS.comp hf (CS.liftT h₁ (by omega) (by omega)) ⟨C₂ + 1, fun a => ?_⟩⟩
  have := h₂ a
  have := ΦT_mono (C := C₂) (C' := C₁ + C₂) (c := c₂) (c' := c₁ + c₂) (by omega) (by omega) (par a)
  dsimp only
  nlinarith
theorem SC.comp {par' : β → ℕ × ℕ × ℕ} {f : β → γ} {g : α → β} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} (hf : SC par' f encMid encOut) (hg : SC par g encIn encMid)
    (hpar : ∀ a, par' (g a) = par a) : SC par (fun a => f (g a)) encIn encOut := by
  obtain ⟨C, c, h⟩ := hf
  exact SC.compCS h hg ⟨C, c, fun a => by rw [hpar a]; omega⟩
def pD (a : ℕ × ℕ × ℕ × List Bool × List ℕ) : ℕ × ℕ × ℕ := (a.1, a.2.1, a.2.2.1)
def pM (a : ℕ × ℕ × ℕ × List Bool) : ℕ × ℕ × ℕ := (a.1, a.2.1, a.2.2.1)
theorem foldl_snoc_fc (l acc : List Bool) : l.foldl (fun acc b => acc ++ [b]) acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih]; simp
theorem length_eB_fc (a : List Bool) : ((encList encBool) a).length = 3 * a.length := by
  rw [length_encList']
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : (encBool b).length = 1 := by cases b <;> rfl
    omega
theorem lsBitsToList : LS (fun l : List Bool => l) tBits (encList encBool) := by
  have h := LS.foldl (encA := encBool) (encL := tBits) (encB := encList encBool)
    (list := fun l : List Bool => l) (init := fun _ => []) (step := fun acc b => acc ++ [b])
    LS.id (LS.const []) (LS.snoc.comp (LS.fst.prod LS.snd)) ⟨3, fun l i _ => by
      rw [foldl_snoc_fc, List.nil_append, length_eB_fc, List.length_take]
      have : min i l.length ≤ l.length := min_le_right _ _
      show _ ≤ 3 * (l.length + 1)
      omega⟩
  exact h.congr fun l => by rw [foldl_snoc_fc, List.nil_append]
theorem lsListToBits : LS (fun l : List Bool => l) (encList encBool) tBits := by
  have hs : LS (fun p : List Bool × Bool => p.1 ++ [p.2]) (encPair tBits encBool) tBits :=
    HypRecov.LS.LS.append LS.fst (LS.singleton.comp LS.snd)
  have h := LS.foldl (encA := encBool) (encL := encList encBool) (encB := tBits)
    (list := fun l : List Bool => l) (init := fun _ => []) (step := fun acc b => acc ++ [b])
    LS.id (LS.const []) hs ⟨1, fun l i _ => by
      rw [foldl_snoc_fc, List.nil_append]
      simp only [Turing.MultiTapeTM.encBits_apply, List.length_take]
      have : min i l.length ≤ l.length := min_le_right _ _
      have := length_eB_fc l
      omega⟩
  exact h.congr fun l => by rw [foldl_snoc_fc, List.nil_append]
theorem min_len_take (l : List α) (c : ℕ) : l.take c = l.take (min c l.length) := by
  rcases le_total c l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le h, List.take_length]
theorem min_len_drop (l : List α) (c : ℕ) : l.drop c = l.drop (min c l.length) := by
  rcases le_total c l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_of_length_le h, List.drop_length]
theorem lsMinLenU {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => min p.2 p.1.length) (encPair (encList enc) tNat) encUnary := by
  have hm : LS (fun p : List α × ℕ => min p.2 p.1.length) (encPair (encList enc) tNat) tNat :=
    (LS.ite (LS.le' LS.snd (FLOW.LS.length.comp LS.fst)) LS.snd (FLOW.LS.length.comp LS.fst)).congr
      fun p => by
        by_cases h : p.2 ≤ p.1.length
        · simp [h]
        · simp [h, min_eq_right (by omega : p.1.length ≤ p.2)]
  have hU : CS (fun n : ℕ => n) (fun n : ℕ => n) tNat encUnary := PL.natToUnary
  refine CS.toLS (CS.comp hU (CS.of_LS hm) ⟨1, fun p => ?_⟩)
  have h1 : min p.2 p.1.length ≤ p.1.length := min_le_right _ _
  have h2 := length_le_length_encList enc p.1
  have h3 := length_encPair (enc₁ := encList enc) (enc₂ := tNat) p
  dsimp only
  omega
theorem lsTakeN {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => p.1.take p.2) (encPair (encList enc) tNat) (encList enc) :=
  (LS.take.comp (LS.fst.prod lsMinLenU)).congr fun p => (min_len_take p.1 p.2).symm
theorem lsDropN {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => p.1.drop p.2) (encPair (encList enc) tNat) (encList enc) :=
  (LS.drop.comp (LS.fst.prod lsMinLenU)).congr fun p => (min_len_drop p.1 p.2).symm
theorem lsBitsTakeN : LS (fun p : List Bool × ℕ => p.1.take p.2) (encPair tBits tNat) tBits :=
  lsListToBits.comp (lsTakeN.comp ((lsBitsToList.comp LS.fst).prod LS.snd))
theorem lsBitsDropN : LS (fun p : List Bool × ℕ => p.1.drop p.2) (encPair tBits tNat) tBits :=
  lsListToBits.comp (lsDropN.comp ((lsBitsToList.comp LS.fst).prod LS.snd))
theorem length_encList_sublist {enc : α ↪ List Bool} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  rw [length_encList', length_encList']
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem length_encList_take_le {enc : α ↪ List Bool} (l : List α) (m : ℕ) :
    (encList enc (l.take m)).length ≤ (encList enc l).length :=
  length_encList_sublist (List.take_sublist m l)
theorem length_encList_drop_le {enc : α ↪ List Bool} (l : List α) (m : ℕ) :
    (encList enc (l.drop m)).length ≤ (encList enc l).length :=
  length_encList_sublist (List.drop_sublist m l)
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
variable {α β : Type}
def zipStep [Inhabited β] (s : List β × List (α × β)) (a : α) : List β × List (α × β) :=
  (s.1.tail, if s.1.isEmpty then s.2 else s.2 ++ [(a, s.1.headD default)])
theorem foldl_zipStep [Inhabited β] (l₁ : List α) (l₂ : List β) (acc : List (α × β)) :
    l₁.foldl zipStep (l₂, acc) = (l₂.drop l₁.length, acc ++ l₁.zip l₂) := by
  induction l₁ generalizing l₂ acc with
  | nil => simp
  | cons a l₁ ih =>
    rw [List.foldl_cons]
    cases l₂ with
    | nil =>
      simp only [zipStep, List.tail_nil, List.isEmpty_nil, if_true]
      rw [ih]; simp
    | cons b l₂ =>
      simp only [zipStep, List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, if_false,
        List.headD_cons]
      rw [ih]; simp
theorem length_encList_zip_le (encA : α ↪ List Bool) (encB : β ↪ List Bool) (l₁ : List α)
    (l₂ : List β) :
    (encList (encPair encA encB) (l₁.zip l₂)).length ≤
      2 * (encList encA l₁).length + (encList encB l₂).length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      have := ih l₂
      simp only [List.zip_cons_cons, FLOW.length_encList', List.map_cons, List.sum_cons,
        length_encPair] at this ⊢
      omega
theorem LS.zip [Inhabited β] {encA : α ↪ List Bool} {encB : β ↪ List Bool} :
    LS (fun q : List α × List β => q.1.zip q.2) (encPair (encList encA) (encList encB))
      (encList (encPair encA encB)) := by
  have hstep : LS (fun s : (List β × List (α × β)) × α => zipStep s.1 s.2)
      (encPair (encPair (encList encB) (encList (encPair encA encB))) encA)
      (encPair (encList encB) (encList (encPair encA encB))) := by
    have hr : LS (fun s : (List β × List (α × β)) × α => s.1.1)
        (encPair (encPair (encList encB) (encList (encPair encA encB))) encA) (encList encB) :=
      LS.fst.comp LS.fst
    have hacc : LS (fun s : (List β × List (α × β)) × α => s.1.2)
        (encPair (encPair (encList encB) (encList (encPair encA encB))) encA)
        (encList (encPair encA encB)) := LS.snd.comp LS.fst
    have ha : LS (fun s : (List β × List (α × β)) × α => s.2)
        (encPair (encPair (encList encB) (encList (encPair encA encB))) encA) encA := LS.snd
    exact (LS.tail.comp hr).prod (LS.ite (LS.isEmpty.comp hr) hacc
      (LS.snoc.comp (hacc.prod (ha.prod ((LS.headD default).comp hr)))))
  have h := LS.foldl (encA := encA) (encL := encList encA)
    (encB := encPair (encList encB) (encList (encPair encA encB)))
    (list := fun q : List α × List β => q.1) (init := fun q => (q.2, []))
    (step := zipStep) LS.fst (LS.snd.prod (LS.const _)) hstep
    ⟨3, fun q i _ => by
      rw [foldl_zipStep, List.nil_append]
      have h1 := length_encList_zip_le encA encB (q.1.take i) q.2
      have h2 := length_encList_take_le encA q.1 i
      have h3 := length_encList_sublist encB (List.drop_sublist ((q.1.take i).length) q.2)
      simp only [length_encPair] at h1 h2 h3 ⊢
      omega⟩
  exact (LS.snd.comp h).congr fun q => by rw [foldl_zipStep, List.nil_append]
abbrev encRegs : RegsN ↪ List Bool := encList (encList (encList encT3))
theorem regAtN_ls : LS (fun q : RegsN × ℕ × ℕ × ℕ => regAtN q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encRegs (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) encT3 := by
  have h1 : LS (fun q : RegsN × ℕ × ℕ × ℕ => q.1.getD q.2.1 [])
      (encPair encRegs (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (encList (encList encT3)) :=
    (K2.getD_ls []).comp (LS.fst.prod (LS.fst.comp LS.snd))
  have h2 : LS (fun q : RegsN × ℕ × ℕ × ℕ => (q.1.getD q.2.1 []).getD q.2.2.1 [])
      (encPair encRegs (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) (encList encT3) :=
    (K2.getD_ls []).comp (h1.prod (LS.fst.comp (LS.snd.comp LS.snd)))
  exact ((K2.getD_ls (0, 0, 0)).comp (h2.prod (LS.snd.comp (LS.snd.comp LS.snd)))).congr
    fun q => rfl
theorem decLevelN_ls : LS (fun q : ℕ × ℕ × ℕ × T3 => decLevelN q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3))) (encOption Turing.MultiTapeTM.encNat) := by
  let E := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encT3))
  have hp : LS (fun q : ℕ × ℕ × ℕ × T3 => q.1) E Turing.MultiTapeTM.encNat := LS.fst
  have hN : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.1) E Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
  have hz : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.2.1) E Turing.MultiTapeTM.encNat := LS.fst.comp (LS.snd.comp LS.snd)
  have hr : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.2.2) E encT3 := LS.snd.comp (LS.snd.comp LS.snd)
  have hpm : LS (fun q : ℕ × ℕ × ℕ × T3 => pm q.1) E Turing.MultiTapeTM.encNat := ls_pm.comp hp
  have ha : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.2.2.1 % pm q.1) E Turing.MultiTapeTM.encNat := LS.mod' (LS.fst.comp hr) hpm
  have hb : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.2.2.2.1 % pm q.1) E Turing.MultiTapeTM.encNat :=
    LS.mod' (LS.fst.comp (LS.snd.comp hr)) hpm
  have hc : LS (fun q : ℕ × ℕ × ℕ × T3 => q.2.2.2.2.2 % pm q.1) E Turing.MultiTapeTM.encNat :=
    LS.mod' (LS.snd.comp (LS.snd.comp hr)) hpm
  have hinv : LS (fun q : ℕ × ℕ × ℕ × T3 => (zOps q.1).inv (q.2.2.2.1 % pm q.1)) E Turing.MultiTapeTM.encNat :=
    ls_zInv.comp (g := fun q : ℕ × ℕ × ℕ × T3 => (q.1, q.2.2.2.1 % pm q.1)) (hp.prod ha)
  have hK : LS (fun q : ℕ × ℕ × ℕ × T3 =>
      (q.2.2.2.2.1 % pm q.1 * (zOps q.1).inv (q.2.2.2.1 % pm q.1)) % pm q.1) E Turing.MultiTapeTM.encNat :=
    LS.mod' (LS.mul' hb hinv) hpm
  have hpow : LS (fun q : ℕ × ℕ × ℕ × T3 => powMod q.2.2.1
      ((q.2.2.2.2.1 % pm q.1 * (zOps q.1).inv (q.2.2.2.1 % pm q.1)) % pm q.1) q.1) E Turing.MultiTapeTM.encNat :=
    ls_powMod.comp (g := fun q : ℕ × ℕ × ℕ × T3 => (q.2.2.1,
      (q.2.2.2.2.1 % pm q.1 * (zOps q.1).inv (q.2.2.2.1 % pm q.1)) % pm q.1, q.1)) (hz.prod (hK.prod hp))
  have hcond : LS (fun q : ℕ × ℕ × ℕ × T3 =>
      decide ((q.2.2.2.2.1 % pm q.1 * (zOps q.1).inv (q.2.2.2.1 % pm q.1)) % pm q.1 < q.2.1) &&
      decide (q.2.2.2.2.2 % pm q.1 = (q.2.2.2.1 % pm q.1 * powMod q.2.2.1
        ((q.2.2.2.2.1 % pm q.1 * (zOps q.1).inv (q.2.2.2.1 % pm q.1)) % pm q.1) q.1) % pm q.1))
      E encBool :=
    FLOW.LS.and' (LS.lt' hK hN) (LS.eq' hc (LS.mod' (LS.mul' ha hpow) hpm))
  have h := LS.ite (LS.eq' ha (LS.const 0)) (LS.const (encOut := encOption Turing.MultiTapeTM.encNat) none)
    (LS.ite hcond (FLOW.LS.someP.comp hK) (LS.const none))
  refine h.congr fun q => ?_
  unfold decLevelN
  simp only [decide_eq_true_eq, Bool.and_eq_true]
theorem length_getD_le (enc : α ↪ List Bool) (l : List α) (i : ℕ) (dflt : α) :
    (enc (l.getD i dflt)).length ≤ (encList enc l).length + (enc dflt).length := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    have := length_le_encList_of_mem enc (List.getElem_mem h)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega
theorem length_regAtN_le (r : RegsN) (φ ρ j : ℕ) :
    (encT3 (regAtN r φ ρ j)).length ≤ (encRegs r).length + 2 := by
  unfold regAtN
  have h1 := length_getD_le encT3 ((r.getD φ []).getD ρ []) j (0, 0, 0)
  have h2 := length_getD_le (encList encT3) (r.getD φ []) ρ []
  have h3 := length_getD_le (encList (encList encT3)) r φ []
  have h4 : (encT3 (0, 0, 0)).length = 2 := by simp
  have h5 : (encRegs r).length = (encList (encList (encList encT3)) r).length := rfl
  simp only [encList_nil, List.length_nil, add_zero] at h1 h2 h3
  omega
theorem length_encList_map_le2 {γ : Type} (ea : α ↪ List Bool) (eb : γ ↪ List Bool) (f : α → γ)
    (l : List α) (h : ∀ x ∈ l, (eb (f x)).length ≤ 2 * (ea x).length) :
    (encList eb (l.map f)).length ≤ 2 * (encList ea l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, FLOW.length_encList', List.sum_cons] at h2 ⊢
    omega
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem t3Sum_lt (p : ℕ) (xs : List T3) :
    (t3Sum p xs).1 ≤ p ∧ (t3Sum p xs).2.1 ≤ p ∧ (t3Sum p xs).2.2 ≤ p := by
  unfold t3Sum
  suffices ∀ acc : T3, acc.1 ≤ p → acc.2.1 ≤ p → acc.2.2 ≤ p →
      (xs.foldl (t3Add p) acc).1 ≤ p ∧ (xs.foldl (t3Add p) acc).2.1 ≤ p ∧
        (xs.foldl (t3Add p) acc).2.2 ≤ p from this _ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  induction xs with
  | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons x xs ih =>
    intro acc _ _ _
    have h := t3Add_lt p acc x
    exact ih _ (le_of_lt_pm h.1) (le_of_lt_pm h.2.1) (le_of_lt_pm h.2.2)
theorem length_compRowsN_le (p l : ℕ) (U : List ℕ) (regs : List RegsN) (C : List ℕ) (φ ρ : ℕ) :
    (encList encT3 (compRowsN p l U regs C φ ρ)).length ≤ (d l + 1) * (10 * (Turing.MultiTapeTM.encNat p).length + 5) := by
  have := length_encList_le encT3 (compRowsN p l U regs C φ ρ) (b := 5 * (Turing.MultiTapeTM.encNat p).length + 2)
    (fun x hx => by
      simp only [compRowsN, List.mem_map, List.mem_range] at hx
      obtain ⟨j, -, rfl⟩ := hx
      have h := t3Sum_lt p (((U.zip regs).filter (fun q => C.contains q.1)).map
        (fun q => regAtN q.2 φ ρ j))
      exact length_encT3_le h.1 h.2.1 h.2.2)
  simp only [compRowsN, List.length_map, List.length_range] at this
  calc _ ≤ (d l + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat p).length + 2) + 1) := this
    _ = _ := by ring
theorem compRowsN_w {p l φ ρ : Y → ℕ} {U C : Y → List ℕ} {regs : Y → List RegsN}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat) (hU : PL sz U encY (encList Turing.MultiTapeTM.encNat))
    (hregs : PL sz regs encY (encList encRegs)) (hC : PL sz C encY (encList Turing.MultiTapeTM.encNat))
    (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hρ : PL sz ρ encY Turing.MultiTapeTM.encNat)
    (hw : ∀ y, wG (l y) ≤ sz y)
    (hr : ∀ y, (d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2) ≤ sz y) :
    PL sz (fun y => compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y) (ρ y)) encY (encList encT3) := by
  have hd : PL sz (fun y => d (l y) + 1) encY Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun n : ℕ => n + 1) (LS.add' LS.natOfUnary (LS.const 1)) (PL.dU.comp_le hl hw)
  have hrange : PL sz (fun y => List.range (d (l y) + 1)) encY (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hd ⟨1, fun y => by
      have := hr y
      have : (d (l y) + 1 + 1) * ((d (l y) + 1).bits.length + 1) ≤
          (d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2) :=
        Nat.mul_le_mul (le_refl _) (by omega)
      omega⟩
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  let E2 := encPair encY Turing.MultiTapeTM.encNat
  have hY : PL S2 (fun q : Y × ℕ => q.1) E2 encY := PL.fst' PL.id
  have hj : PL S2 (fun q : Y × ℕ => q.2) E2 Turing.MultiTapeTM.encNat := PL.snd' PL.id
  have hzip : PL S2 (fun q : Y × ℕ => (U q.1).zip (regs q.1)) E2 (encList (encPair Turing.MultiTapeTM.encNat encRegs)) :=
    PL.ls₂ (f := fun r : List ℕ × List RegsN => r.1.zip r.2) LS.zip
      (hU.comp_le hY fun _ => le_rfl) (hregs.comp_le hY fun _ => le_rfl)
  have hfilt : PL S2 (fun q : Y × ℕ => ((U q.1).zip (regs q.1)).filter (fun r => (C q.1).contains r.1))
      E2 (encList (encPair Turing.MultiTapeTM.encNat encRegs)) := by
    have ht : PL (fun r : (Y × ℕ) × (ℕ × RegsN) => S2 r.1) (fun r => (C r.1.1).contains r.2.1)
        (encPair E2 (encPair Turing.MultiTapeTM.encNat encRegs)) encBool :=
      ALG.PL.contains' (hC.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl) (PL.fst' (PL.snd' PL.id))
    exact ALG.PL.filterW hzip ht
  have hmap : PL S2 (fun q : Y × ℕ => (((U q.1).zip (regs q.1)).filter
      (fun r => (C q.1).contains r.1)).map (fun r => regAtN r.2 (φ q.1) (ρ q.1) q.2)) E2 (encList encT3) := by
    have hf : PL (fun r : (Y × ℕ) × (ℕ × RegsN) => S2 r.1)
        (fun r => regAtN r.2.2 (φ r.1.1) (ρ r.1.1) r.1.2) (encPair E2 (encPair Turing.MultiTapeTM.encNat encRegs)) encT3 :=
      PL.ls (f := fun q : RegsN × ℕ × ℕ × ℕ => regAtN q.1 q.2.1 q.2.2.1 q.2.2.2)
        (g := fun r : (Y × ℕ) × (ℕ × RegsN) => (r.2.2, φ r.1.1, ρ r.1.1, r.1.2)) regAtN_ls
        ((PL.snd' (PL.snd' PL.id)).prod (((hφ.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl)).prod
          (((hρ.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl)).prod (PL.snd' (PL.fst' PL.id)))))
    refine ALG.PL.mapW hfilt hf ?_
    obtain ⟨c, hc⟩ := hfilt.length_le
    refine ⟨2 * c, fun q => ?_⟩
    have h1 := length_encList_map_le2 (encPair Turing.MultiTapeTM.encNat encRegs) encT3
      (fun r => regAtN r.2 (φ q.1) (ρ q.1) q.2)
      (((U q.1).zip (regs q.1)).filter (fun r => (C q.1).contains r.1)) (fun r _ => by
        have e1 := length_encPair (enc₁ := Turing.MultiTapeTM.encNat) (enc₂ := encRegs) r
        have := length_regAtN_le r.2 (φ q.1) (ρ q.1) q.2
        omega)
    have := hc q
    dsimp only at this ⊢
    nlinarith
  have hsum : PL S2 (fun q : Y × ℕ => t3Sum (p q.1) ((((U q.1).zip (regs q.1)).filter
      (fun r => (C q.1).contains r.1)).map (fun r => regAtN r.2 (φ q.1) (ρ q.1) q.2))) E2 encT3 :=
    PL.ls₂ (f := fun r : ℕ × List T3 => t3Sum r.1 r.2) ls_t3Sum (hp.comp_le hY fun _ => le_rfl) hmap
  refine (ALG.PL.mapW hrange hsum ⟨10, fun y => ?_⟩).congr fun y => rfl
  have := length_compRowsN_le (p y) (l y) (U y) (regs y) (C y) (φ y) (ρ y)
  have := hr y
  have : (d (l y) + 1) * (10 * (Turing.MultiTapeTM.encNat (p y)).length + 5) ≤
      10 * ((d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2)) := by nlinarith
  unfold compRowsN at *
  omega
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
abbrev encSeeds : List (List (List Bool)) ↪ List Bool := encList (encList eB)
theorem sampDecodeN_w {p N l : Y → ℕ} {s : Y → List Bool} {rows : Y → List T3}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hN : PL sz N encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hs : PL sz s encY eB) (hrows : PL sz rows encY (encList encT3)) (hw : ∀ y, wG (l y) ≤ sz y) :
    PL sz (fun y => sampDecodeN (p y) (N y) (l y) (s y) (rows y)) encY (encOption Turing.MultiTapeTM.encNat) := by
  have hz := seedZ_w hl hs hw
  let S2 : Y × T3 → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × T3 => q.1) (encPair encY encT3) encY := PL.fst' PL.id
  have hf : PL S2 (fun q : Y × T3 => decLevelN (p q.1) (N q.1) (seedZ (l q.1) (s q.1)) q.2)
      (encPair encY encT3) (encOption Turing.MultiTapeTM.encNat) :=
    PL.ls (f := fun q : ℕ × ℕ × ℕ × T3 => decLevelN q.1 q.2.1 q.2.2.1 q.2.2.2)
      (g := fun q : Y × T3 => (p q.1, N q.1, seedZ (l q.1) (s q.1), q.2)) decLevelN_ls
      ((hp.comp_le hY fun _ => le_rfl).prod ((hN.comp_le hY fun _ => le_rfl).prod
        ((hz.comp_le hY fun _ => le_rfl).prod (PL.snd' PL.id))))
  exact ALG.PL.findSomeW (f := fun y r => decLevelN (p y) (N y) (seedZ (l y) (s y)) r) hrows hf
theorem repDecodeN_w {p N l B : Y → ℕ} {seeds : Y → List (List Bool)} {rows : Y → ℕ → List T3}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hN : PL sz N encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hB : PL sz B encY Turing.MultiTapeTM.encNat) (hseeds : PL sz seeds encY (encList eB))
    (hrows : PL (fun q : Y × ℕ => sz q.1) (fun q => rows q.1 q.2) (encPair encY Turing.MultiTapeTM.encNat)
      (encList encT3))
    (hw : ∀ y, wG (l y) ≤ sz y) (hBr : ∀ y, (B y + 1) * ((B y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => repDecodeN (p y) (N y) (l y) (B y) (seeds y) (rows y)) encY (encOption Turing.MultiTapeTM.encNat) := by
  have hrange : PL sz (fun y => List.range (B y)) encY (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hB ⟨1, fun y => by have := hBr y; omega⟩
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := PL.fst' PL.id
  have hsd : PL S2 (fun q : Y × ℕ => (seeds q.1).getD q.2 []) (encPair encY Turing.MultiTapeTM.encNat) eB :=
    PL.ls (f := fun r : List (List Bool) × ℕ => r.1.getD r.2 [])
      (g := fun q : Y × ℕ => (seeds q.1, q.2)) (K2.getD_ls [])
      ((hseeds.comp_le hY fun _ => le_rfl).prod (PL.snd' PL.id))
  have hf : PL S2 (fun q : Y × ℕ => sampDecodeN (p q.1) (N q.1) (l q.1) ((seeds q.1).getD q.2 [])
      (rows q.1 q.2)) (encPair encY Turing.MultiTapeTM.encNat) (encOption Turing.MultiTapeTM.encNat) :=
    sampDecodeN_w (hp.comp_le hY fun _ => le_rfl) (hN.comp_le hY fun _ => le_rfl)
      (hl.comp_le hY fun _ => le_rfl) hsd hrows fun q => hw q.1
  exact ALG.PL.findSomeW (f := fun y ρ => sampDecodeN (p y) (N y) (l y) ((seeds y).getD ρ []) (rows y ρ))
    hrange hf
theorem optionMap_eq {γ δ : Type} (o : Option γ) (g : γ → δ) (dflt : γ) :
    o.map g = if o.isSome then some (g (o.getD dflt)) else none := by
  cases o <;> rfl
theorem compQueryN_w {p n l B φ : Y → ℕ} {U C : Y → List ℕ} {seeds : Y → List (List (List Bool))}
    {regs : Y → List RegsN}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hB : PL sz B encY Turing.MultiTapeTM.encNat) (hU : PL sz U encY (encList Turing.MultiTapeTM.encNat))
    (hseeds : PL sz seeds encY encSeeds) (hregs : PL sz regs encY (encList encRegs))
    (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hC : PL sz C encY (encList Turing.MultiTapeTM.encNat))
    (hw : ∀ y, wG (l y) ≤ sz y) (hBr : ∀ y, (B y + 1) * ((B y).bits.length + 1) ≤ sz y)
    (hr : ∀ y, (d (l y) + 2) * ((d (l y) + 1).bits.length + (Turing.MultiTapeTM.encNat (p y)).length + 2) ≤ sz y) :
    PL sz (fun y => compQueryN (p y) (n y) (l y) (B y) (U y) (seeds y) (regs y) (φ y) (C y)) encY
      (encOption (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := by
  let S2 : Y × ℕ → ℕ := fun q => sz q.1
  have hY : PL S2 (fun q : Y × ℕ => q.1) (encPair encY Turing.MultiTapeTM.encNat) encY := PL.fst' PL.id
  have hrows : PL S2 (fun q : Y × ℕ => compRowsN (p q.1) (l q.1) (U q.1) (regs q.1) (C q.1) (φ q.1) q.2)
      (encPair encY Turing.MultiTapeTM.encNat) (encList encT3) :=
    compRowsN_w (hp.comp_le hY fun _ => le_rfl) (hl.comp_le hY fun _ => le_rfl)
      (hU.comp_le hY fun _ => le_rfl) (hregs.comp_le hY fun _ => le_rfl)
      (hC.comp_le hY fun _ => le_rfl) (hφ.comp_le hY fun _ => le_rfl) (PL.snd' PL.id)
      (fun q => hw q.1) (fun q => hr q.1)
  have hsd : PL sz (fun y => (seeds y).getD (φ y) []) encY (encList eB) :=
    PL.ls (f := fun r : List (List (List Bool)) × ℕ => r.1.getD r.2 [])
      (g := fun y => (seeds y, φ y)) (K2.getD_ls []) (hseeds.prod hφ)
  have hrep : PL sz (fun y => repDecodeN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
      (compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y))) encY (encOption Turing.MultiTapeTM.encNat) :=
    repDecodeN_w (rows := fun y ρ => compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y) ρ) hp
      (ALG.PL.natMul' hn hn) hl hB hsd hrows hw hBr
  have hget : PL sz (fun y => (repDecodeN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
      (compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y))).getD 0) encY Turing.MultiTapeTM.encNat := ALG.PL.getD' 0 hrep
  have hdm : PL sz (fun y => ((repDecodeN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
      (compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y))).getD 0 / n y,
      (repDecodeN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
      (compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y))).getD 0 % n y)) encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    PL.ls (f := fun q : ℕ × ℕ => (q.1 / q.2, q.1 % q.2))
      (g := fun y => ((repDecodeN (p y) (n y * n y) (l y) (B y) ((seeds y).getD (φ y) [])
        (compRowsN (p y) (l y) (U y) (regs y) (C y) (φ y))).getD 0, n y)) LS.natDivMod (hget.prod hn)
  have h := PL.ite (ALG.PL.isSome' hrep) (ALG.PL.some' hdm) (PL.const none)
  refine h.congr fun y => ?_
  unfold compQueryN
  rw [optionMap_eq _ _ 0]
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
abbrev encE : ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat
abbrev encSt : List (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool := encPair (encList encE) (encList encE)
def mxSt (st : List (ℕ × ℕ)) : ℕ := st.foldr (fun q m => max (max q.1 q.2) m) 0
theorem mxSt_le_iff (st : List (ℕ × ℕ)) (M : ℕ) : mxSt st ≤ M ↔ ∀ q ∈ st, q.1 ≤ M ∧ q.2 ≤ M := by
  induction st with
  | nil => simp [mxSt]
  | cons q st ih =>
    simp only [mxSt, List.foldr_cons] at ih ⊢
    simp only [List.mem_cons, forall_eq_or_imp, max_le_iff, ih]
theorem le_mxSt {st : List (ℕ × ℕ)} {q : ℕ × ℕ} (h : q ∈ st) : q.1 ≤ mxSt st ∧ q.2 ≤ mxSt st :=
  (mxSt_le_iff st _).1 le_rfl q h
theorem labOf_le (st : List (ℕ × ℕ)) (u : ℕ) : labOf st u ≤ max (mxSt st) u := by
  unfold labOf
  split
  · rename_i q hq
    exact le_max_of_le_left (le_mxSt (List.mem_of_find?_eq_some hq)).2
  · exact le_max_right _ _
theorem mxSt_relabel (st : List (ℕ × ℕ)) (a b : ℕ) : mxSt (relabel st a b) ≤ max (mxSt st) a := by
  rw [mxSt_le_iff]
  intro q hq
  simp only [relabel, List.mem_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  have := le_mxSt hr
  refine ⟨le_max_of_le_left this.1, ?_⟩
  split_ifs
  · exact le_max_right _ _
  · exact le_max_of_le_left this.2
theorem length_encE_le {q : ℕ × ℕ} {M : ℕ} (h1 : q.1 ≤ M) (h2 : q.2 ≤ M) :
    (encE q).length ≤ 3 * (Turing.MultiTapeTM.encNat M).length + 1 := by
  have := FLOW.length_bits_le_of_le' h1
  have := FLOW.length_bits_le_of_le' h2
  simp only [length_encPair, encNat_apply] at *
  omega
theorem length_encList_le_mx (st : List (ℕ × ℕ)) {M : ℕ} (h : mxSt st ≤ M) :
    (encList encE st).length ≤ st.length * (6 * (Turing.MultiTapeTM.encNat M).length + 3) := by
  have := length_encList_le encE st (b := 3 * (Turing.MultiTapeTM.encNat M).length + 1) fun q hq =>
    length_encE_le ((mxSt_le_iff st M).1 h q hq).1 ((mxSt_le_iff st M).1 h q hq).2
  calc _ ≤ _ := this
    _ = _ := by ring
theorem labOf_ls : LS (fun r : List (ℕ × ℕ) × ℕ => labOf r.1 r.2) (encPair (encList encE) Turing.MultiTapeTM.encNat)
    Turing.MultiTapeTM.encNat := by
  have hf : LS (fun r : List (ℕ × ℕ) × ℕ => r.1.find? fun q => (fun t : ℕ × (ℕ × ℕ) =>
      decide (t.2.1 = t.1)) (r.2, q)) (encPair (encList encE) Turing.MultiTapeTM.encNat) (encOption encE) :=
    FLOW.LS.findWith (LS.natEq.comp (LS.fst.comp LS.snd |>.prod LS.fst)) LS.snd LS.fst
  have h := LS.ite (FLOW.LS.optionIsSome.comp hf)
    (LS.snd.comp ((FLOW.LS.optionGetD (0, 0)).comp hf)) LS.snd
  refine h.congr fun r => ?_
  unfold labOf
  have e : (fun q : ℕ × ℕ => (q.1 == r.2)) = fun q => decide (q.1 = r.2) := by
    funext q; exact beq_eq_decide q.1 r.2
  rw [e]
  cases r.1.find? (fun q => decide (q.1 = r.2)) <;> rfl
def szR (r : List (ℕ × ℕ) × ℕ × ℕ) : ℕ := (r.1.length + 1) * ((Turing.MultiTapeTM.encNat r.2.1).length + 1)
theorem length_relabel_le (st : List (ℕ × ℕ)) (a b : ℕ) :
    (encList encE (relabel st a b)).length ≤ (encList encE st).length + 2 * st.length * (Turing.MultiTapeTM.encNat a).length := by
  induction st with
  | nil => simp [relabel]
  | cons q st ih =>
    simp only [relabel, List.map_cons] at ih ⊢
    simp only [FLOW.length_encList', List.map_cons, List.sum_cons, length_encPair,
      List.length_cons] at ih ⊢
    have : (Turing.MultiTapeTM.encNat (if q.2 = b then a else q.2)).length ≤ (Turing.MultiTapeTM.encNat q.2).length + (Turing.MultiTapeTM.encNat a).length := by
      split_ifs <;> omega
    nlinarith
theorem relabel_pl : PL szR (fun r : List (ℕ × ℕ) × ℕ × ℕ => relabel r.1 r.2.1 r.2.2)
    (encPair (encList encE) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encList encE) := by
  have hf : LS (fun t : (ℕ × ℕ) × (ℕ × ℕ) => (t.2.1, if t.2.2 = t.1.2 then t.1.1 else t.2.2))
      (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encE) encE :=
    (LS.fst.comp LS.snd).prod ((LS.ite (LS.natEq.comp ((LS.snd.comp LS.snd).prod (LS.snd.comp LS.fst)))
      (LS.fst.comp LS.fst) (LS.snd.comp LS.snd)).congr
        (g := fun t : (ℕ × ℕ) × (ℕ × ℕ) => if t.2.2 = t.1.2 then t.1.1 else t.2.2)
        fun t => by simp only [decide_eq_true_eq])
  have h := PL.mapWith (sz := szR) (szf := fun _ => 0) (PL.of_LS hf) (PL.snd' PL.id) (PL.fst' PL.id)
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
    ⟨2, fun r => by
      have h1 := length_relabel_le r.1 r.2.1 r.2.2
      have h2 : (encList encE r.1).length ≤ (encPair (encList encE) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) r).length := by
        rw [length_encPair]; omega
      have e : (r.1.map fun q => (q.1, if q.2 = r.2.2 then r.2.1 else q.2)) = relabel r.1 r.2.1 r.2.2 := rfl
      dsimp only
      rw [e]
      unfold szR
      nlinarith⟩
  exact h.congr fun r => rfl
def szA (r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) : ℕ :=
  (r.1.1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt r.1.1)).length + (Turing.MultiTapeTM.encNat r.2.1).length + 1)
theorem bits_max_le (a b : ℕ) : (Turing.MultiTapeTM.encNat (max a b)).length ≤ (Turing.MultiTapeTM.encNat a).length + (Turing.MultiTapeTM.encNat b).length := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega
theorem addEdge_pl : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => addEdge r.1 r.2)
    (encPair encSt encE) encSt := by
  let E := encPair encSt encE
  have hst : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1) E (encList encE) :=
    PL.fst' (PL.fst' PL.id)
  have hF : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2) E (encList encE) :=
    PL.snd' (PL.fst' PL.id)
  have he : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => r.2) E encE := PL.snd' PL.id
  have ha : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => labOf r.1.1 r.2.1) E Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun t : List (ℕ × ℕ) × ℕ => labOf t.1 t.2) labOf_ls (hst.prod (PL.fst' he))
  have hb : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => labOf r.1.1 r.2.2) E Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun t : List (ℕ × ℕ) × ℕ => labOf t.1 t.2) labOf_ls (hst.prod (PL.snd' he))
  have hrel : PL szA (fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      relabel r.1.1 (labOf r.1.1 r.2.1) (labOf r.1.1 r.2.2)) E (encList encE) :=
    relabel_pl.comp_le (g := fun r : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (r.1.1, labOf r.1.1 r.2.1, labOf r.1.1 r.2.2)) (hst.prod (ha.prod hb)) fun r => by
      unfold szR szA
      apply Nat.mul_le_mul_left
      have h1 := FLOW.length_bits_le_of_le' (labOf_le r.1.1 r.2.1)
      have h2 := bits_max_le (mxSt r.1.1) r.2.1
      simp only [encNat_apply] at h1 h2 ⊢
      omega
  have h := PL.ite (ALG.PL.natEq' ha hb) (PL.fst' PL.id) (hrel.prod (ALG.PL.snoc' hF he))
  exact h.congr fun r => by unfold addEdge; simp only [decide_eq_true_eq]
def dedupStep (acc : List ℕ) (a : ℕ) : List ℕ := if acc.contains a then acc else a :: acc
theorem foldl_dedupStep (l : List ℕ) : l.reverse.foldl dedupStep [] = l.dedup := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    unfold dedupStep
    by_cases h : a ∈ l
    · rw [if_pos (by simpa [List.mem_dedup] using h), List.dedup_cons_of_mem h]
    · rw [if_neg (by simpa [List.mem_dedup] using h), List.dedup_cons_of_notMem h]
theorem dedup_ls : LS (fun l : List ℕ => l.dedup) (encList Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) := by
  have hstep : LS (fun q : List ℕ × ℕ => dedupStep q.1 q.2) (encPair (encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      (encList Turing.MultiTapeTM.encNat) :=
    LS.ite (FLOW.LS.natContains.comp (LS.snd.prod LS.fst)) LS.fst (LS.cons.comp (LS.snd.prod LS.fst))
  have h := LS.foldl (encA := Turing.MultiTapeTM.encNat) (encL := encList Turing.MultiTapeTM.encNat) (encB := encList Turing.MultiTapeTM.encNat)
    (list := fun l : List ℕ => l.reverse) (init := fun _ => []) (step := dedupStep) LS.reverse
    (LS.const _) hstep ⟨1, fun l i _ => by
      have hinv := foldl_inv (fun acc : List ℕ => acc.Nodup ∧ ∀ x ∈ acc, x ∈ l) dedupStep
        (l.reverse.take i) [] ⟨List.nodup_nil, fun x hx => by simp at hx⟩ (fun acc a ha hP => by
          unfold dedupStep
          split_ifs with hc
          · exact hP
          · refine ⟨List.nodup_cons.2 ⟨by simpa using hc, hP.1⟩, fun x hx => ?_⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact List.mem_reverse.1 (List.mem_of_mem_take ha)
            · exact hP.2 x hx)
      have := FLOW.length_encList_le_of_nodup_subset Turing.MultiTapeTM.encNat hinv.1 hinv.2
      omega⟩
  exact h.congr fun l => foldl_dedupStep l
theorem sum_ite_le (a x : ℕ) : ∀ K : List ℕ, K.Nodup → (K.map fun c => if a = c then x else 0).sum ≤ x
  | [], _ => by simp
  | c :: K, hK => by
    rw [List.nodup_cons] at hK
    simp only [List.map_cons, List.sum_cons]
    by_cases h : a = c
    · subst h
      have : (K.map fun c => if a = c then x else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨c', hc', rfl⟩ := hy
        rw [if_neg (by rintro rfl; exact hK.1 hc')]
      simp [this]
    · rw [if_neg h, zero_add]; exact sum_ite_le a x K hK.2
theorem sum_classes_le (g : ℕ × ℕ → ℕ) (K : List ℕ) (hK : K.Nodup) :
    ∀ st : List (ℕ × ℕ), (K.map fun c => ((st.filter fun q => q.2 = c).map g).sum).sum ≤ (st.map g).sum
  | [] => by simp
  | q :: st => by
    have ih := sum_classes_le g K hK st
    have e : (K.map fun c => (((q :: st).filter fun q => q.2 = c).map g).sum) =
        (K.map fun c => (if q.2 = c then g q else 0) + ((st.filter fun q => q.2 = c).map g).sum) := by
      refine List.map_congr_left fun c _ => ?_
      rw [List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all
    rw [e, List.sum_map_add]
    have := sum_ite_le q.2 (g q) K hK
    simp only [List.map_cons, List.sum_cons]
    omega
theorem sum_map_two_mul_add {γ : Type} (K : List γ) (f : γ → ℕ) :
    (K.map fun c => 2 * f c + 1).sum = 2 * (K.map f).sum + K.length := by
  induction K with
  | nil => simp
  | cons c K ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
theorem sum_g_le (st : List (ℕ × ℕ)) :
    2 * (st.map fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1).sum + st.length ≤
      (st.map fun q => 2 * (encE q).length + 1).sum := by
  induction st with
  | nil => simp
  | cons q st ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, length_encPair] at ih ⊢
    omega
theorem parts_size (st : List (ℕ × ℕ)) :
    (encList (encList Turing.MultiTapeTM.encNat) (parts st)).length ≤ (encList encE st).length := by
  unfold parts
  rw [FLOW.length_encList', List.map_map, FLOW.length_encList']
  set K := (st.map (·.2)).dedup with hK
  have e : ∀ c, (encList Turing.MultiTapeTM.encNat ((st.filter fun q => q.2 = c).map (·.1))).length =
      ((st.filter fun q => q.2 = c).map fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1).sum := by
    intro c; rw [FLOW.length_encList', List.map_map]; rfl
  have h0 : (K.map ((fun l => 2 * (encList Turing.MultiTapeTM.encNat l).length + 1) ∘
      fun c => (st.filter fun q => q.2 = c).map (·.1))).sum =
      (K.map fun c => 2 * ((st.filter fun q => q.2 = c).map
        fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1).sum + 1).sum := by
    congr 1; refine List.map_congr_left fun c _ => ?_; simp only [Function.comp_apply, e]
  rw [h0, sum_map_two_mul_add]
  have h1 := sum_classes_le (fun q => 2 * (Turing.MultiTapeTM.encNat q.1).length + 1) K (List.nodup_dedup _) st
  have h2 : K.length ≤ st.length := by
    have := (List.dedup_sublist (st.map (·.2))).length_le
    simpa [hK] using this
  have h3 := sum_g_le st
  omega
theorem parts_ls : LS parts (encList encE) (encList (encList Turing.MultiTapeTM.encNat)) := by
  have hK : LS (fun st : List (ℕ × ℕ) => (st.map (·.2)).dedup) (encList encE) (encList Turing.MultiTapeTM.encNat) :=
    dedup_ls.comp (LS.map LS.snd LS.id)
  have hf : LS (fun t : List (ℕ × ℕ) × ℕ => (t.1.filter fun q => q.2 = t.2).map (·.1))
      (encPair (encList encE) Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) :=
    LS.map LS.fst (FLOW.LS.filterWith (t := fun r : ℕ × (ℕ × ℕ) => decide (r.2.2 = r.1))
      (LS.natEq.comp ((LS.snd.comp LS.snd).prod LS.fst)) LS.snd LS.fst)
  have h := LS.mapWith (f := fun t : List (ℕ × ℕ) × ℕ => (t.1.filter fun q => q.2 = t.2).map (·.1))
    (par := fun st => st) hf LS.id hK ⟨1, fun st => by
      have := parts_size st
      unfold parts at this
      dsimp only at this ⊢
      omega⟩
  exact h.congr fun st => rfl
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
theorem addEdges_inv (V : ℕ) : ∀ (es : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)),
    (∀ e ∈ es, e.1 ≤ V ∧ e.2 ≤ V) →
    (es.foldl addEdge s).1.length = s.1.length ∧ mxSt (es.foldl addEdge s).1 ≤ max (mxSt s.1) V ∧
      ∃ sub : List (ℕ × ℕ), sub.Sublist es ∧ (es.foldl addEdge s).2 = s.2 ++ sub
  | [], s, _ => ⟨rfl, le_max_left _ _, [], List.Sublist.slnil, by simp⟩
  | e :: es, s, hes => by
    have he := hes e List.mem_cons_self
    have hes' : ∀ e ∈ es, e.1 ≤ V ∧ e.2 ≤ V := fun e' h => hes e' (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons]
    obtain ⟨h1, h2, sub, hsub, h3⟩ := addEdges_inv V es (addEdge s e) hes'
    have hA : (addEdge s e).1.length = s.1.length ∧ mxSt (addEdge s e).1 ≤ max (mxSt s.1) V ∧
        ((addEdge s e).2 = s.2 ∨ (addEdge s e).2 = s.2 ++ [e]) := by
      unfold addEdge
      split_ifs
      · exact ⟨rfl, le_max_left _ _, Or.inl rfl⟩
      · refine ⟨length_relabel _ _ _, (mxSt_relabel _ _ _).trans ?_, Or.inr rfl⟩
        have := labOf_le s.1 e.1
        omega
    refine ⟨h1.trans hA.1, h2.trans (by have := hA.2.1; omega), ?_⟩
    rcases hA.2.2 with h | h
    · exact ⟨sub, hsub.cons e, by rw [h3, h]⟩
    · exact ⟨e :: sub, hsub.cons_cons e, by rw [h3, h]; simp⟩
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
def fmStep (q : List ℕ → Option (ℕ × ℕ)) (acc : List (ℕ × ℕ)) (C : List ℕ) : List (ℕ × ℕ) :=
  if (q C).isSome then acc ++ [(q C).getD (0, 0)] else acc
theorem foldl_fmStep (q : List ℕ → Option (ℕ × ℕ)) (l : List (List ℕ)) (acc : List (ℕ × ℕ)) :
    l.foldl (fmStep q) acc = acc ++ l.filterMap q := by
  induction l generalizing acc with
  | nil => simp
  | cons C l ih =>
    rw [List.foldl_cons, ih, List.filterMap_cons]
    unfold fmStep
    cases h : q C <;> simp
theorem filterMap_bound (q : List ℕ → Option (ℕ × ℕ)) (V : ℕ)
    (hV : ∀ C e, q C = some e → e.1 ≤ V ∧ e.2 ≤ V) (l : List (List ℕ)) :
    mxSt (l.filterMap q) ≤ V := by
  rw [mxSt_le_iff]
  intro e he
  obtain ⟨C, -, hC⟩ := List.mem_filterMap.1 he
  exact hV C e hC
theorem filterMapW {l : Y → List (List ℕ)} {q : Y → List ℕ → Option (ℕ × ℕ)} {V : Y → ℕ}
    (hl : PL sz l encY (encList (encList Turing.MultiTapeTM.encNat)))
    (hq : PL (fun r : Y × List ℕ => sz r.1) (fun r => q r.1 r.2) (encPair encY (encList Turing.MultiTapeTM.encNat))
      (encOption encE))
    (hV : ∀ y C e, q y C = some e → e.1 ≤ V y ∧ e.2 ≤ V y)
    (hsz : ∀ y, ((l y).length + 1) * (2 * (Turing.MultiTapeTM.encNat (V y)).length + 1) ≤ sz y) :
    PL sz (fun y => (l y).filterMap (q y)) encY (encList encE) := by
  let S3 : (Y × List (ℕ × ℕ)) × List ℕ → ℕ := fun r => sz r.1.1
  let E3 := encPair (encPair encY (encList encE)) (encList Turing.MultiTapeTM.encNat)
  have hq3 : PL S3 (fun r : (Y × List (ℕ × ℕ)) × List ℕ => q r.1.1 r.2) E3 (encOption encE) :=
    hq.comp_le (g := fun r : (Y × List (ℕ × ℕ)) × List ℕ => (r.1.1, r.2))
      ((PL.fst' (PL.fst' PL.id)).prod (PL.snd' PL.id)) fun _ => le_rfl
  have hacc : PL S3 (fun r : (Y × List (ℕ × ℕ)) × List ℕ => r.1.2) E3 (encList encE) :=
    PL.snd' (PL.fst' PL.id)
  have hstep : PL S3 (fun r : (Y × List (ℕ × ℕ)) × List ℕ => fmStep (q r.1.1) r.1.2 r.2) E3
      (encList encE) :=
    (PL.ite (ALG.PL.isSome' hq3) (ALG.PL.snoc' hacc (ALG.PL.getD' (0, 0) hq3)) hacc).congr
      fun r => rfl
  have h := ALG.PL.foldW (encS := encList encE) (step := fun y => fmStep (q y)) (init := fun _ => [])
    hl (PL.const []) hstep ⟨3, fun y i _ => by
      rw [foldl_fmStep, List.nil_append]
      have h1 := length_encList_le_mx _ (filterMap_bound (q y) (V y) (hV y) ((l y).take i))
      have h2 : ((l y).take i |>.filterMap (q y)).length ≤ (l y).length :=
        (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)
      have h3 := hsz y
      have h4 : ((l y).take i |>.filterMap (q y)).length * (6 * (Turing.MultiTapeTM.encNat (V y)).length + 3) ≤
          3 * (((l y).length + 1) * (2 * (Turing.MultiTapeTM.encNat (V y)).length + 1)) := by
        have := Nat.mul_le_mul_right (6 * (Turing.MultiTapeTM.encNat (V y)).length + 3)
          (show ((l y).take i |>.filterMap (q y)).length ≤ (l y).length + 1 by omega)
        nlinarith
      omega⟩
  exact h.congr fun y => by rw [foldl_fmStep, List.nil_append]
theorem bits_le_add_of_le_max {a b c : ℕ} (h : a ≤ max b c) :
    (Turing.MultiTapeTM.encNat a).length ≤ (Turing.MultiTapeTM.encNat b).length + (Turing.MultiTapeTM.encNat c).length :=
  (FLOW.length_bits_le_of_le' h).trans (bits_max_le b c)
theorem length_encList_append' {γ : Type} (enc : γ ↪ List Bool) (a b : List γ) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  rw [FLOW.length_encList', FLOW.length_encList', FLOW.length_encList', List.map_append,
    List.sum_append]
theorem phase_w {q : Y → List ℕ → Option (ℕ × ℕ)} {s : Y → List (ℕ × ℕ) × List (ℕ × ℕ)} {V : Y → ℕ}
    (hq : PL (fun r : Y × List ℕ => sz r.1) (fun r => q r.1 r.2) (encPair encY (encList Turing.MultiTapeTM.encNat))
      (encOption encE))
    (hs : PL sz s encY encSt)
    (hV : ∀ y C e, q y C = some e → e.1 ≤ V y ∧ e.2 ≤ V y)
    (hsz : ∀ y, ((s y).1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (s y).1)).length + 2 * (Turing.MultiTapeTM.encNat (V y)).length + 3)
      ≤ sz y) :
    PL sz (fun y => phase (q y) (s y)) encY encSt := by
  have hparts : PL sz (fun y => parts (s y).1) encY (encList (encList Turing.MultiTapeTM.encNat)) :=
    PL.ls parts_ls (PL.fst' hs)
  have hes : PL sz (fun y => (parts (s y).1).filterMap (q y)) encY (encList encE) :=
    filterMapW hparts hq hV fun y => by
      have h0 := hsz y
      have h1 := parts_length_le (s y).1
      have : ((parts (s y).1).length + 1) * (2 * (Turing.MultiTapeTM.encNat (V y)).length + 1) ≤
          ((s y).1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (s y).1)).length + 2 * (Turing.MultiTapeTM.encNat (V y)).length + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have hesV : ∀ y, ∀ e ∈ (parts (s y).1).filterMap (q y), e.1 ≤ V y ∧ e.2 ≤ V y := fun y e he => by
    obtain ⟨C, -, hC⟩ := List.mem_filterMap.1 he
    exact hV y C e hC
  obtain ⟨cs, hcs⟩ := hs.length_le
  obtain ⟨ce, hce⟩ := hes.length_le
  have h := PL.foldl (encA := encE) (encL := encList encE) (encB := encSt) (szs := szA)
    (list := fun y => (parts (s y).1).filterMap (q y)) (init := s) (step := addEdge) hes hs addEdge_pl
    ⟨2 * cs + ce + 14, fun y i _ => by
      set es := (parts (s y).1).filterMap (q y) with hes_def
      obtain ⟨h1, h2, sub, hsub, h3⟩ := addEdges_inv (V y) (es.take i) (s y)
        (fun e he => hesV y e (List.mem_of_mem_take he))
      have hA := length_encList_le_mx _ h2
      have hB := bits_max_le (mxSt (s y).1) (V y)
      rw [h1] at hA
      have hC : (encList encE sub).length ≤ (encList encE es).length :=
        length_encList_sublist encE (hsub.trans (List.take_sublist i es))
      have hD : (encList encE (s y).2).length ≤ (encSt (s y)).length := by
        rw [length_encPair]; omega
      have hE := hcs y
      have hF := hce y
      have hG := hsz y
      rw [length_encPair, h3, length_encList_append']
      have hH : (s y).1.length * (6 * (Turing.MultiTapeTM.encNat (max (mxSt (s y).1) (V y))).length + 3) ≤
          6 * (((s y).1.length + 1) *
            ((Turing.MultiTapeTM.encNat (mxSt (s y).1)).length + 2 * (Turing.MultiTapeTM.encNat (V y)).length + 3)) := by
        have := Nat.mul_le_mul_left (s y).1.length
          (show 6 * (Turing.MultiTapeTM.encNat (max (mxSt (s y).1) (V y))).length + 3 ≤
            6 * ((Turing.MultiTapeTM.encNat (mxSt (s y).1)).length + 2 * (Turing.MultiTapeTM.encNat (V y)).length + 3) by omega)
        nlinarith
      dsimp only at hE hF ⊢
      nlinarith⟩
    ⟨1, fun y i hi => by
      have hesV' := hesV y
      generalize (parts (s y).1).filterMap (q y) = es at hi hesV' ⊢
      obtain ⟨h1, h2, -, -, -⟩ := addEdges_inv (V y) (es.take i) (s y)
        (fun e he => hesV' e (List.mem_of_mem_take he))
      have he := hesV' es[i] (List.getElem_mem hi)
      have hB := bits_le_add_of_le_max h2
      have hb := FLOW.length_bits_le_of_le' he.1
      have hG := hsz y
      have key : szA ((es.take i).foldl addEdge (s y), es[i]) ≤ sz y := by
        unfold szA
        rw [h1]
        refine le_trans (Nat.mul_le_mul_left _ ?_) hG
        simp only [encNat_apply] at hB hb ⊢
        omega
      omega⟩
  exact h.congr fun y => rfl
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
abbrev FD := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (List (List Bool)) × List RegsN
abbrev encFD : FD ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
    (encPair (encList Turing.MultiTapeTM.encNat) (encPair encSeeds (encList encRegs)))))))
def ΦFD (x : FD) : ℕ :=
  wG x.2.2.1 + (x.2.2.2.1 + 1) * ((Turing.MultiTapeTM.encNat x.2.2.2.1).length + 1) +
    (x.2.2.2.2.1 + 1) * ((Turing.MultiTapeTM.encNat x.2.2.2.2.1).length + 1) +
    (d x.2.2.1 + 2) * ((d x.2.2.1 + 1).bits.length + (Turing.MultiTapeTM.encNat x.1).length + 2) +
    (x.2.2.2.2.2.1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (initSt x.2.2.2.2.2.1).1)).length +
      3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) +
    x.2.2.2.1 * x.2.2.2.2.2.1.length * (6 * (Turing.MultiTapeTM.encNat x.2.1).length + 3)
theorem decLevelN_lt {p N z : ℕ} {r : T3} {k : ℕ} (h : decLevelN p N z r = some k) : k < N := by
  unfold decLevelN at h
  split_ifs at h with h1 h2
  cases h; exact h2.1
theorem repDecodeN_lt {p N l B : ℕ} {seeds : List (List Bool)} {rows : ℕ → List T3} {k : ℕ}
    (h : repDecodeN p N l B seeds rows = some k) : k < N := by
  obtain ⟨ρ, -, hρ⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hρ
  exact decLevelN_lt hr
theorem compQueryN_bound {p n l B : ℕ} {U : List ℕ} {seeds : List (List (List Bool))}
    {regs : List RegsN} {φ : ℕ} {C : List ℕ} {e : ℕ × ℕ}
    (h : compQueryN p n l B U seeds regs φ C = some e) : e.1 ≤ n ∧ e.2 ≤ n := by
  unfold compQueryN at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have hlt := repDecodeN_lt hk
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp at hlt
  · exact ⟨(Nat.div_lt_iff_lt_mul hn |>.2 hlt).le, (Nat.mod_lt _ hn).le⟩
def borStep (x : FD) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (φ : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  phase (compQueryN x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 φ) s
theorem borStep_inv (x : FD) (M : ℕ) (hM : x.2.1 ≤ M) : ∀ (xs : List ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (k : ℕ),
    s.1.length = x.2.2.2.2.2.1.length → mxSt s.1 ≤ M → (∀ e ∈ s.2, e.1 ≤ x.2.1 ∧ e.2 ≤ x.2.1) →
    s.2.length ≤ k * x.2.2.2.2.2.1.length →
    (xs.foldl (borStep x) s).1.length = x.2.2.2.2.2.1.length ∧ mxSt (xs.foldl (borStep x) s).1 ≤ M ∧
      (∀ e ∈ (xs.foldl (borStep x) s).2, e.1 ≤ x.2.1 ∧ e.2 ≤ x.2.1) ∧
      (xs.foldl (borStep x) s).2.length ≤ (k + xs.length) * x.2.2.2.2.2.1.length
  | [], s, k, h1, h2, h3, h4 => ⟨h1, h2, h3, by simpa using h4⟩
  | φ :: xs, s, k, h1, h2, h3, h4 => by
    rw [List.foldl_cons]
    set q := compQueryN x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 φ
    have hes : ∀ e ∈ (parts s.1).filterMap q, e.1 ≤ x.2.1 ∧ e.2 ≤ x.2.1 := fun e he => by
      obtain ⟨C, -, hC⟩ := List.mem_filterMap.1 he
      exact compQueryN_bound hC
    obtain ⟨g1, g2, sub, hsub, g3⟩ := addEdges_inv x.2.1 ((parts s.1).filterMap q) s hes
    have hlen : sub.length ≤ x.2.2.2.2.2.1.length := by
      have := hsub.length_le
      have := List.length_filterMap_le q (parts s.1)
      have := parts_length_le s.1
      omega
    have e1 : borStep x s φ = ((parts s.1).filterMap q).foldl addEdge s := rfl
    have := borStep_inv x M hM xs (borStep x s φ) (k + 1) (by rw [e1, g1, h1])
      (by rw [e1]; exact g2.trans (max_le h2 hM))
      (by
        rw [e1, g3]
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact h3 e he
        · exact hes e (hsub.subset he))
      (by rw [e1, g3, List.length_append]; nlinarith)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem initSt_inv (x : FD) :
    (initSt x.2.2.2.2.2.1).1.length = x.2.2.2.2.2.1.length ∧
      (∀ e ∈ (initSt x.2.2.2.2.2.1).2, e.1 ≤ x.2.1 ∧ e.2 ≤ x.2.1) ∧
      (initSt x.2.2.2.2.2.1).2.length ≤ 0 * x.2.2.2.2.2.1.length := by
  simp [initSt]
end HypRecov.IMPL.AGM
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
def szs (r : (FD × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ) : ℕ :=
  ΦFD r.1.1 + (r.1.2.1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt r.1.2.1)).length + 2 * (Turing.MultiTapeTM.encNat r.1.1.2.1).length + 3)
theorem borStep_pl : PL szs (fun r : (FD × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => borStep r.1.1 r.1.2 r.2)
    (encPair (encPair encFD encSt) Turing.MultiTapeTM.encNat) encSt := by
  let Y2 := ((FD × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ) × List ℕ
  let S2 : Y2 → ℕ := fun r => szs r.1
  let E2 := encPair (encPair (encPair encFD encSt) Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat)
  have hx : PL S2 (fun r : Y2 => r.1.1.1) E2 encFD := PL.fst' (PL.fst' (PL.fst' PL.id))
  have hq : PL S2 (fun r : Y2 => compQueryN r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.1.1.2.2.2.2.1
      r.1.1.1.2.2.2.2.2.1 r.1.1.1.2.2.2.2.2.2.1 r.1.1.1.2.2.2.2.2.2.2 r.1.2 r.2) E2
      (encOption encE) :=
    compQueryN_w (PL.fst' hx) (PL.fst' (PL.snd' hx)) (PL.fst' (PL.snd' (PL.snd' hx)))
      (PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx)))))
      (PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx))))))
      (PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx)))))))
      (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx)))))))
      (PL.snd' (PL.fst' PL.id)) (PL.snd' PL.id)
      (fun r => by simp only [S2, szs, ΦFD]; omega)
      (fun r => by simp only [S2, szs, ΦFD, encNat_apply]; omega)
      (fun r => by simp only [S2, szs, ΦFD]; omega)
  have h := phase_w (Y := (FD × (List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ) (sz := szs)
    (q := fun r C => compQueryN r.1.1.1 r.1.1.2.1 r.1.1.2.2.1 r.1.1.2.2.2.2.1
      r.1.1.2.2.2.2.2.1 r.1.1.2.2.2.2.2.2.1 r.1.1.2.2.2.2.2.2.2 r.2 C)
    (s := fun r => r.1.2) (V := fun r => r.1.1.2.1) hq (PL.snd' (PL.fst' PL.id))
    (fun r C e he => compQueryN_bound he) (fun r => by unfold szs; omega)
  exact h.congr fun r => rfl
theorem initSt_ls : LS (fun U : List ℕ => initSt U) (encList Turing.MultiTapeTM.encNat) encSt :=
  ((LS.map (f := fun u : ℕ => (u, u)) (enc := Turing.MultiTapeTM.encNat) (encB := encE) (LS.id.prod LS.id) LS.id).prod
    (LS.const [])).congr fun U => rfl
theorem forestDecodeN_pl : PL ΦFD (fun x : FD => forestDecodeN x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) encFD (encList encE) := by
  have hU : PL ΦFD (fun x : FD => x.2.2.2.2.2.1) encFD (encList Turing.MultiTapeTM.encNat) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))))
  have hL : PL ΦFD (fun x : FD => x.2.2.2.1) encFD Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have hrange : PL ΦFD (fun x : FD => List.range x.2.2.2.1) encFD (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hL ⟨1, fun x => by simp only [ΦFD, encNat_apply]; omega⟩
  have hinit : PL ΦFD (fun x : FD => initSt x.2.2.2.2.2.1) encFD encSt := PL.ls initSt_ls hU
  have h := PL.foldlWith (sz := ΦFD) (encP := encFD) (encA := Turing.MultiTapeTM.encNat) (encL := encList Turing.MultiTapeTM.encNat)
    (encB := encSt) (szs := szs) (par := fun x : FD => x) (list := fun x : FD => List.range x.2.2.2.1)
    (init := fun x : FD => initSt x.2.2.2.2.2.1) (step := borStep) PL.id hrange hinit borStep_pl
    ⟨13, fun x i _ => by
      have hΦ : ΦFD x ≥ (x.2.2.2.2.2.1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (initSt x.2.2.2.2.2.1).1)).length +
          3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) + x.2.2.2.1 * x.2.2.2.2.2.1.length * (6 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) := by
        unfold ΦFD; omega
      set U := x.2.2.2.2.2.1 with hUdef
      set M := max (mxSt (initSt U).1) x.2.1
      obtain ⟨i1, i2, i3⟩ := initSt_inv x
      obtain ⟨g1, g2, g3, g4⟩ := borStep_inv x M (le_max_right _ _) ((List.range x.2.2.2.1).take i)
        (initSt U) 0 i1 (le_max_left _ _) i2 i3
      rw [← hUdef] at g1 g4
      set st := ((List.range x.2.2.2.1).take i).foldl (borStep x) (initSt U)
      have hA := length_encList_le_mx st.1 g2
      have hB : mxSt st.2 ≤ x.2.1 := (mxSt_le_iff _ _).2 g3
      have hC := length_encList_le_mx st.2 hB
      have hD : (Turing.MultiTapeTM.encNat M).length ≤ (Turing.MultiTapeTM.encNat (mxSt (initSt U).1)).length + (Turing.MultiTapeTM.encNat x.2.1).length :=
        bits_max_le _ _
      have hE : st.2.length ≤ x.2.2.2.1 * U.length := by
        refine g4.trans (Nat.mul_le_mul_right _ ?_)
        simp
      rw [g1] at hA
      have hF : U.length * (6 * (Turing.MultiTapeTM.encNat M).length + 3) ≤
          6 * ((U.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (initSt U).1)).length + 3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3)) := by
        have := Nat.mul_le_mul_left U.length (show 6 * (Turing.MultiTapeTM.encNat M).length + 3 ≤
          6 * ((Turing.MultiTapeTM.encNat (mxSt (initSt U).1)).length + 3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) by omega)
        nlinarith
      have hG : st.2.length * (6 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) ≤
          x.2.2.2.1 * U.length * (6 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) := Nat.mul_le_mul_right _ hE
      rw [length_encPair]
      omega⟩
    ⟨2, fun x i hi => by
      have hΦ : ΦFD x ≥ (x.2.2.2.2.2.1.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt (initSt x.2.2.2.2.2.1).1)).length +
          3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) := by
        unfold ΦFD; omega
      set U := x.2.2.2.2.2.1 with hUdef
      set M := max (mxSt (initSt U).1) x.2.1
      obtain ⟨i1, i2, i3⟩ := initSt_inv x
      obtain ⟨g1, g2, -, -⟩ := borStep_inv x M (le_max_right _ _) ((List.range x.2.2.2.1).take i)
        (initSt U) 0 i1 (le_max_left _ _) i2 i3
      rw [← hUdef] at g1
      have hD : (Turing.MultiTapeTM.encNat (mxSt ((List.take i (List.range x.2.2.2.1)).foldl (borStep x) (initSt U)).1)).length
          ≤ (Turing.MultiTapeTM.encNat (mxSt (initSt U).1)).length + (Turing.MultiTapeTM.encNat x.2.1).length := bits_le_add_of_le_max g2
      unfold szs
      simp only
      rw [g1]
      have : (U.length + 1) * ((Turing.MultiTapeTM.encNat (mxSt ((List.take i (List.range x.2.2.2.1)).foldl (borStep x)
          (initSt U)).1)).length + 2 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) ≤ (U.length + 1) *
          ((Turing.MultiTapeTM.encNat (mxSt (initSt U).1)).length + 3 * (Turing.MultiTapeTM.encNat x.2.1).length + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      omega⟩
  exact (PL.snd' h).congr fun x => rfl
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.IMPL.AGM HypRecov.AGM
def adjF (F : List (ℕ × ℕ)) (x y : ℕ) : Bool := (x != y) && FIN.fAdjB F x y
def labelsOfL (n : ℕ) (F : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun v =>
    ((List.range n).find? (fun u => (ALG.reachL n (adjF F) (fun _ => false) v).contains u)).getD v
def forestAdj (n : ℕ) (F : List (ℕ × ℕ)) (u v : Fin n) : Prop := u ≠ v ∧ FIN.fAdjB F u.val v.val = true
theorem forestAdj_symm (n : ℕ) (F : List (ℕ × ℕ)) : Std.Symm (forestAdj n F) :=
  ⟨fun u v h => ⟨fun e => h.1 e.symm, by rw [FIN.fAdjB_symm]; exact h.2⟩⟩
def forestG (n : ℕ) (F : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj := forestAdj n F
  symm := forestAdj_symm n F
  loopless := ⟨fun u h => h.1 rfl⟩
theorem forestG_adj {n : ℕ} {F : List (ℕ × ℕ)} {u v : Fin n} :
    (forestG n F).Adj u v ↔ u ≠ v ∧ FIN.fAdjB F u.val v.val = true := Iff.rfl
theorem adjF_iff (n : ℕ) (F : List (ℕ × ℕ)) (u v : Fin n) :
    adjF F u v = true ↔ (forestG n F).Adj u v := by
  rw [forestG_adj]
  unfold adjF
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Fin.val_inj]
theorem rtg_RF_lt {n : ℕ} {F : List (ℕ × ℕ)} {v b : ℕ} (hv : v < n)
    (h : Relation.ReflTransGen (FIN.RF F n) v b) : b < n := by
  induction h with
  | refl => exact hv
  | tail _ hbc _ => exact hbc.2
theorem rtg_RF_iff {n : ℕ} (F : List (ℕ × ℕ)) (v u : Fin n) :
    Relation.ReflTransGen (FIN.RF F n) v.val u.val ↔
      Relation.ReflTransGen (fun a b => (forestG n F).Adj a b ∧ a ∉ (∅ : Finset (Fin n)) ∧
        b ∉ (∅ : Finset (Fin n))) v u := by
  constructor
  · intro h
    suffices ∀ c, Relation.ReflTransGen (FIN.RF F n) v.val c → ∀ hc : c < n,
        Relation.ReflTransGen (fun a b => (forestG n F).Adj a b ∧ a ∉ (∅ : Finset (Fin n)) ∧
          b ∉ (∅ : Finset (Fin n))) v ⟨c, hc⟩ from this _ h u.2
    intro c hc
    induction hc with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c' hab hbc ih =>
      intro hc'
      have hb : b < n := rtg_RF_lt v.2 hab
      have ih' := ih hb
      by_cases hbc' : b = c'
      · subst hbc'; exact ih'
      · exact ih'.tail ⟨forestG_adj.2 ⟨fun e => hbc' (congrArg Fin.val e), hbc.1⟩, by simp, by simp⟩
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact ih.tail ⟨(forestG_adj.1 hbc.1).2, c.2⟩
theorem mem_reachL_forest {n : ℕ} (F : List (ℕ × ℕ)) (v u : Fin n) :
    u.val ∈ ALG.reachL n (adjF F) (fun _ => false) v ↔ u.val ∈ FIN.reachF F n v.val := by
  have h := ALG.M.toFS_reachL (G := forestG n F) (X := ∅) (adj := adjF F) (avoid := fun _ => false)
    (adjF_iff n F) (by simp) v
  rw [← ALG.M.mem_toFS, h, ALG.M.mem_rc, FIN.mem_reachF F v.2, rtg_RF_iff]
theorem labelsOf_eqL (n : ℕ) (F : List (ℕ × ℕ)) : FIN.labelsOf n F = labelsOfL n F := by
  unfold FIN.labelsOf labelsOfL
  refine List.map_congr_left fun v hv => ?_
  have hv' := List.mem_range.1 hv
  congr 1
  refine List.find?_congr fun u hu => ?_
  have hu' := List.mem_range.1 hu
  have := mem_reachL_forest F ⟨v, hv'⟩ ⟨u, hu'⟩
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact this.symm
def triN (vals : List ℕ) (i : ℕ) : T3 := (vals.getD i 0, vals.getD (i + 1) 0, vals.getD (i + 2) 0)
def t3Sub (p : ℕ) (x y : T3) : T3 :=
  ((x.1 + (pm p - y.1 % pm p)) % pm p, (x.2.1 + (pm p - y.2.1 % pm p)) % pm p,
    (x.2.2 + (pm p - y.2.2 % pm p)) % pm p)
def cntW (D : List (List ℕ)) (u v : ℕ) : ℕ := FIN.cntD D u v
def finEntry (p n l L B D1 : ℕ) (seeds : List (List (List Bool))) (vals : List ℕ) (D : List (List ℕ))
    (a φ ρ j : ℕ) : T3 :=
  t3Sub p (triN vals (CORE.fIdx L B D1 a φ ρ j 0))
    (measN p l (n * n) (seedAt seeds φ ρ) (incN p n (List.range n) (cntW D) a) j)
def finRegsN (p n l L B D1 : ℕ) (seeds : List (List (List Bool))) (vals : List ℕ) (D : List (List ℕ)) :
    List RegsN :=
  (List.range n).map fun a => (List.range L).map fun φ => (List.range B).map fun ρ =>
    (List.range D1).map fun j => finEntry p n l L B D1 seeds vals D a φ ρ j
def finCompN (p n l L B D1 : ℕ) (seeds : List (List (List Bool))) (vals : List ℕ) (D : List (List ℕ)) :
    List ℕ :=
  labelsOfL n (forestDecodeN p n l L B (List.range n) seeds (finRegsN p n l L B D1 seeds vals D))
theorem castT_t3Sub {p : ℕ} (hp : 0 < p) (x y : T3) :
    castT p (t3Sub p x y) = castT p x - castT p y := by
  have h1 : ∀ a b : ℕ, (((a + (p - b % p)) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
    intro a b
    have hb : b % p ≤ p := (Nat.mod_lt _ hp).le
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  simp only [castT, t3Sub, pm_of_pos hp, h1, Prod.mk_sub_mk]
theorem castT_triN {p : ℕ} (vals : List ℕ) (i : ℕ) : castT p (triN vals i) = CORE.triOf vals i := rfl
theorem zipWith_map_map {α β γ δ : Type*} (f : β → γ → δ) (g : α → β) (h : α → γ) (l : List α) :
    List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem castRegs_maps (p L B D1 : ℕ) (f : ℕ → ℕ → ℕ → T3) :
    castRegs p ((List.range L).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j => f φ ρ j) =
      (List.range L).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j =>
        castT p (f φ ρ j) := by
  simp only [castRegs, List.map_map, Function.comp_def]
theorem subRegs_maps {p : ℕ} (L B D1 : ℕ) (f g : ℕ → ℕ → ℕ → Tri p) :
    FIN.subRegs ((List.range L).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j => f φ ρ j)
      ((List.range L).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j => g φ ρ j) =
      (List.range L).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j =>
        f φ ρ j - g φ ρ j := by
  unfold FIN.subRegs
  rw [zipWith_map_map]
  congr 1; funext φ
  rw [zipWith_map_map]
  congr 1; funext ρ
  rw [zipWith_map_map]
theorem finComp_eqN {p : ℕ} [Fact p.Prime] (n l L B D1 : ℕ) (hD1 : D1 = GF.d l + 1)
    (seeds : List (List (List Bool))) (vals : List ℕ) (D : List (List ℕ)) :
    FIN.finComp n l L B p seeds (CORE.unflat p n L B D1 vals) D =
      some (finCompN p n l L B D1 seeds vals D) := by
  subst hD1
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold FIN.finComp
  rw [if_pos (by simp [CORE.unflat])]
  congr 1
  rw [labelsOf_eqL]
  unfold finCompN
  congr 1
  rw [← forestDecode_castRegs]
  congr 1
  unfold CORE.unflat FIN.allRegs finRegsN
  rw [zipWith_map_map, List.map_map]
  congr 1; funext a
  rw [Function.comp_apply, ← castRegs_vertexRegsN hp, vertexRegsN, castRegs_maps, castRegs_maps, subRegs_maps]
  congr 1; funext φ; congr 1; funext ρ; congr 1; funext j
  simp only [finEntry, castT_t3Sub hp, castT_triN]
  rfl
theorem finDecF_eqN (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) :
    CORE.finDecF n r k ρ vals D = some (finCompN (CORE.finPrimeL n r k ρ) n (agmLevel n) (agmL n)
      (CORE.finB n) (CORE.finD1 n) (CORE.finSeeds n r k ρ) vals D) := by
  have : Fact (CORE.finPrimeL n r k ρ).Prime := ⟨by unfold CORE.finPrimeL; exact PR.pickPrime_prime _ _ _ _⟩
  exact finComp_eqN n (agmLevel n) (agmL n) (CORE.finB n) (CORE.finD1 n) rfl _ vals D
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
def mStep (P L : Y → ℕ) (s : Y → List Bool) (x : Y → ℕ → ℕ) (j : Y → ℕ) (st : Y × ℕ × T3) :
    Y × ℕ × T3 :=
  (st.1, st.2.1 + 1, measTerm (P st.1) (L st.1) (s st.1) (x st.1) (j st.1) st.2.2 st.2.1)
theorem mStep_iter (P L : Y → ℕ) (s : Y → List Bool) (x : Y → ℕ → ℕ) (j : Y → ℕ) (y : Y) (k : ℕ) :
    (mStep P L s x j)^[k] (y, 0, (0, 0, 0)) =
      (y, k, (List.range k).foldl (measTerm (P y) (L y) (s y) (x y) (j y)) (0, 0, 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.foldl_append]
    rfl
theorem foldl_measTerm_bound (p l : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) (xs : List ℕ) (acc : T3)
    (hacc : (encT3 acc).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2) :
    (encT3 (xs.foldl (measTerm p l s x j) acc)).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons i xs ih => exact ih _ (length_encT3_t3Add p acc _)
theorem length_bits_le_of_le_sq {k s : ℕ} (h : k ≤ (s + 1) ^ 2) : (Turing.MultiTapeTM.encNat k).length ≤ 2 * (s + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  apply Nat.size_le.2
  have h1 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  calc k ≤ (s + 1) ^ 2 := h
    _ < (2 ^ (s + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (2 * (s + 1)) := by rw [← pow_mul, mul_comm]
theorem mStep_pl {P L j : Y → ℕ} {s : Y → List Bool} {x : Y → ℕ → ℕ}
    (hP : PL sz P encY Turing.MultiTapeTM.encNat) (hL : PL sz L encY Turing.MultiTapeTM.encNat) (hs : PL sz s encY eB)
    (hj : PL sz j encY Turing.MultiTapeTM.encNat)
    (hx : PL (fun q : Y × ℕ => sz q.1) (fun q => x q.1 q.2) (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (hw : ∀ y, wG (L y) ≤ sz y) :
    PL (fun st : Y × ℕ × T3 => sz st.1) (mStep P L s x j) (encPair encY (encPair Turing.MultiTapeTM.encNat encT3))
      (encPair encY (encPair Turing.MultiTapeTM.encNat encT3)) := by
  let S : Y × ℕ × T3 → ℕ := fun st => sz st.1
  let E := encPair encY (encPair Turing.MultiTapeTM.encNat encT3)
  have hY : PL S (fun st => st.1) E encY := PL.fst' PL.id
  have hi : PL S (fun st => st.2.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
  have hacc : PL S (fun st => st.2.2) E encT3 := PL.snd' (PL.snd' PL.id)
  have hP' : PL S (fun st => P st.1) E Turing.MultiTapeTM.encNat := hP.comp_le hY fun _ => le_rfl
  have hL' : PL S (fun st => L st.1) E Turing.MultiTapeTM.encNat := hL.comp_le hY fun _ => le_rfl
  have hs' : PL S (fun st => s st.1) E eB := hs.comp_le hY fun _ => le_rfl
  have hj' : PL S (fun st => j st.1) E Turing.MultiTapeTM.encNat := hj.comp_le hY fun _ => le_rfl
  have hx' : PL S (fun st => x st.1 st.2.1) E Turing.MultiTapeTM.encNat :=
    hx.comp_le (g := fun st : Y × ℕ × T3 => (st.1, st.2.1)) (hY.prod hi) fun _ => le_rfl
  have hc : PL S (fun st => coefN (P st.1) (L st.1) (s st.1) st.2.1 (j st.1)) E encT3 :=
    coefN_w hP' hL' hs' hi hj' fun st => hw st.1
  have hsc : PL S (fun st => t3Scale (P st.1) (x st.1 st.2.1)
      (coefN (P st.1) (L st.1) (s st.1) st.2.1 (j st.1))) E encT3 :=
    PL.ls (f := fun q : ℕ × ℕ × T3 => t3Scale q.1 q.2.1 q.2.2)
      (g := fun st : Y × ℕ × T3 => (P st.1, x st.1 st.2.1,
        coefN (P st.1) (L st.1) (s st.1) st.2.1 (j st.1))) ls_t3Scale (hP'.prod (hx'.prod hc))
  have hadd : PL S (fun st => measTerm (P st.1) (L st.1) (s st.1) (x st.1) (j st.1) st.2.2 st.2.1)
      E encT3 :=
    PL.ls (f := fun q : ℕ × T3 × T3 => t3Add q.1 q.2.1 q.2.2)
      (g := fun st : Y × ℕ × T3 => (P st.1, st.2.2, t3Scale (P st.1) (x st.1 st.2.1)
        (coefN (P st.1) (L st.1) (s st.1) st.2.1 (j st.1)))) ls_t3Add (hP'.prod (hacc.prod hsc))
  have hsucc : PL S (fun st => st.2.1 + 1) E Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun n : ℕ => n + 1) (LS.add' LS.id (LS.const 1)) hi
  exact hY.prod (hsucc.prod hadd)
theorem measN_w [Inhabited Y] {P L N j : Y → ℕ} {s : Y → List Bool} {x : Y → ℕ → ℕ}
    (hP : PL sz P encY Turing.MultiTapeTM.encNat) (hL : PL sz L encY Turing.MultiTapeTM.encNat) (hN : PL sz N encY Turing.MultiTapeTM.encNat)
    (hs : PL sz s encY eB) (hj : PL sz j encY Turing.MultiTapeTM.encNat)
    (hx : PL (fun q : Y × ℕ => sz q.1) (fun q => x q.1 q.2) (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
    (hw : ∀ y, wG (L y) ≤ sz y) (hNb : ∀ y, N y ≤ (sz y + 1) ^ 2) :
    PL sz (fun y => measN (P y) (L y) (N y) (s y) (x y) (j y)) encY encT3 := by
  obtain ⟨cP, hcP⟩ := hP.length_le
  have hit := FLOW.CS.iterate (Φ := sz) (encIn := encY) (encB := encPair encY (encPair Turing.MultiTapeTM.encNat encT3))
    (n := N) (init := fun y => (y, 0, ((0, 0, 0) : T3))) (step := mStep P L s x j)
    (Φs := fun st => sz st.1) hN (PL.id.prod (PL.const _)) (mStep_pl hP hL hs hj hx hw)
    (PolyBounded.of_forall_le 1 2 fun y => by
      have := hNb y
      have : (sz y + 1) ^ 2 ≤ (sz y + (encY y).length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega)
    ⟨5 * cP + 10, fun y k hk => by
      rw [mStep_iter]
      have h1 := length_bits_le_of_le_sq (hk.trans (hNb y))
      have h2 := foldl_measTerm_bound (P y) (L y) (s y) (x y) (j y) (List.range k) (0, 0, 0)
        (length_encT3_zero (P y))
      have h3 := hcP y
      simp only [length_encPair] at h1 h2 h3 ⊢
      nlinarith⟩
    ⟨1, fun y k hk => by
      show sz ((mStep P L s x j)^[k] (y, 0, ((0, 0, 0) : T3))).1 ≤ _
      rw [mStep_iter]; simp only; omega⟩
  have h2 : PL sz (fun y => ((mStep P L s x j)^[N y] (y, 0, ((0, 0, 0) : T3))).2.2) encY encT3 :=
    PL.snd' (PL.snd' hit)
  exact h2.congr fun y => by rw [mStep_iter]; rfl
theorem incN_w {p n a i : Y → ℕ} {U : Y → List ℕ} {w : Y → ℕ → ℕ → ℕ}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hU : PL sz U encY (encList Turing.MultiTapeTM.encNat))
    (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hi : PL sz i encY Turing.MultiTapeTM.encNat)
    (hw : PL (fun q : Y × ℕ × ℕ => sz q.1) (fun q => w q.1 q.2.1 q.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat) :
    PL sz (fun y => incN (p y) (n y) (U y) (w y) (a y) (i y)) encY Turing.MultiTapeTM.encNat := by
  have hdm : PL sz (fun y => (i y / n y, i y % n y)) encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
    PL.ls (f := fun q : ℕ × ℕ => (q.1 / q.2, q.1 % q.2)) LS.natDivMod (hi.prod hn)
  have hu : PL sz (fun y => i y / n y) encY Turing.MultiTapeTM.encNat := PL.fst' hdm
  have hv : PL sz (fun y => i y % n y) encY Turing.MultiTapeTM.encNat := PL.snd' hdm
  have hwv : PL sz (fun y => w y (i y / n y) (i y % n y)) encY Turing.MultiTapeTM.encNat :=
    hw.comp_le (g := fun y => (y, i y / n y, i y % n y)) (PL.id.prod (hu.prod hv)) fun _ => le_rfl
  have hpm : PL sz (fun y => pm (p y)) encY Turing.MultiTapeTM.encNat := PL.ls ls_pm hp
  have hwm : PL sz (fun y => w y (i y / n y) (i y % n y) % pm (p y)) encY Turing.MultiTapeTM.encNat :=
    PL.ls₂ (f := fun q : ℕ × ℕ => q.1 % q.2) HypRecov.LS.LS.natMod hwv hpm
  have hneg : PL sz (fun y => (pm (p y) - w y (i y / n y) (i y % n y) % pm (p y)) % pm (p y))
      encY Turing.MultiTapeTM.encNat :=
    PL.ls₂ (f := fun q : ℕ × ℕ => q.1 % q.2) HypRecov.LS.LS.natMod (ALG.PL.natSub' hpm hwm) hpm
  have hc : PL sz (fun y => decide (i y / n y < i y % n y) && (U y).contains (i y / n y) &&
      (U y).contains (i y % n y)) encY encBool :=
    ALG.PL.and' (ALG.PL.and' (ALG.PL.natLt' hu hv) (ALG.PL.contains' hU hu)) (ALG.PL.contains' hU hv)
  have hin := PL.ite hc (PL.ite (ALG.PL.natEq' ha hu) hwm
    (PL.ite (ALG.PL.natEq' ha hv) hneg (PL.const 0))) (PL.const (encOut := Turing.MultiTapeTM.encNat) 0)
  refine hin.congr fun y => ?_
  unfold incN
  by_cases h1 : i y / n y < i y % n y <;> by_cases h2 : i y / n y ∈ U y <;>
    by_cases h3 : i y % n y ∈ U y <;> simp [h1, h2, h3]
abbrev MI := ℕ × ℕ × ℕ × List ℕ × List Bool × ℕ × ℕ
abbrev encMI : MI ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair (encList Turing.MultiTapeTM.encNat) (encPair eB
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))))
def ΦM (m : MI) : ℕ := wG m.2.1 + m.2.2.1
theorem measIncN_w {Z : Type} [Inhabited Z] {encZ : Z ↪ List Bool} {m : Z → MI}
    {w : Z → ℕ → ℕ → ℕ} (szZ' : Z → ℕ)
    (hm : PL szZ' m encZ encMI)
    (hw : PL (fun q : Z × ℕ × ℕ => szZ' q.1) (fun q => w q.1 q.2.1 q.2.2)
      (encPair encZ (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat)
    (hΦ : ∀ z, ΦM (m z) ≤ szZ' z) :
    PL szZ' (fun z => measN (m z).1 (m z).2.1 ((m z).2.2.1 * (m z).2.2.1) (m z).2.2.2.2.1
      (incN (m z).1 (m z).2.2.1 (m z).2.2.2.1 (w z) (m z).2.2.2.2.2.1) (m z).2.2.2.2.2.2) encZ encT3 := by
  have hp : PL szZ' (fun z => (m z).1) encZ Turing.MultiTapeTM.encNat := PL.fst' hm
  have hl : PL szZ' (fun z => (m z).2.1) encZ Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' hm)
  have hn : PL szZ' (fun z => (m z).2.2.1) encZ Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' (PL.snd' hm))
  have hU : PL szZ' (fun z => (m z).2.2.2.1) encZ (encList Turing.MultiTapeTM.encNat) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' hm)))
  have hs : PL szZ' (fun z => (m z).2.2.2.2.1) encZ eB :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hm))))
  have ha : PL szZ' (fun z => (m z).2.2.2.2.2.1) encZ Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hm)))))
  have hj : PL szZ' (fun z => (m z).2.2.2.2.2.2) encZ Turing.MultiTapeTM.encNat :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hm)))))
  let S2 : Z × ℕ → ℕ := fun q => szZ' q.1
  have hZ : PL S2 (fun q : Z × ℕ => q.1) (encPair encZ Turing.MultiTapeTM.encNat) encZ := PL.fst' PL.id
  have hx : PL S2 (fun q : Z × ℕ => incN (m q.1).1 (m q.1).2.2.1 (m q.1).2.2.2.1 (w q.1)
      (m q.1).2.2.2.2.2.1 q.2) (encPair encZ Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
    have hw2 : PL (fun r : (Z × ℕ) × ℕ × ℕ => S2 r.1) (fun r => w r.1.1 r.2.1 r.2.2)
        (encPair (encPair encZ Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
      hw.comp_le (g := fun r : (Z × ℕ) × ℕ × ℕ => (r.1.1, r.2))
        ((PL.fst' (PL.fst' PL.id)).prod (PL.snd' PL.id)) fun _ => le_rfl
    exact incN_w (hp.comp_le hZ fun _ => le_rfl) (hn.comp_le hZ fun _ => le_rfl)
      (hU.comp_le hZ fun _ => le_rfl) (ha.comp_le hZ fun _ => le_rfl) (PL.snd' PL.id) hw2
  have hN : PL szZ' (fun z => (m z).2.2.1 * (m z).2.2.1) encZ Turing.MultiTapeTM.encNat := ALG.PL.natMul' hn hn
  exact measN_w hp hl hN hs hj hx (fun z => by have := hΦ z; unfold ΦM at this; omega)
    (fun z => by
      have := hΦ z; unfold ΦM at this
      have : (m z).2.2.1 ≤ szZ' z := by omega
      nlinarith)
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
def indN (A : List ℕ) (u v : ℕ) : ℕ := if A.contains u && A.contains v then 1 else 0
theorem cast_indN {p : ℕ} (A : List ℕ) (u v : ℕ) :
    ((indN A u v : ℕ) : ZMod p) = if u ∈ A ∧ v ∈ A then 1 else 0 := by
  unfold indN
  by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> simp [h1, h2]
theorem castT_measIndN {p : ℕ} (hp : 0 < p) (l n : ℕ) (U A : List ℕ) (s : List Bool) (a j : ℕ) :
    castT p (measN p l (n * n) s (incN p n U (indN A) a) j) =
      meas p l (n * n) s (inc n U (fun u v => if u ∈ A ∧ v ∈ A then 1 else 0) a) j := by
  rw [castT_measN hp]
  congr 1
  funext i
  rw [cast_incN hp]
  congr 1
  funext u v
  exact cast_indN A u v
theorem measIndN_pl : PL (fun z : MI × List ℕ => ΦM z.1)
    (fun z => measN z.1.1 z.1.2.1 (z.1.2.2.1 * z.1.2.2.1) z.1.2.2.2.2.1
      (incN z.1.1 z.1.2.2.1 z.1.2.2.2.1 (indN z.2) z.1.2.2.2.2.2.1) z.1.2.2.2.2.2.2)
    (encPair encMI (encList Turing.MultiTapeTM.encNat)) encT3 := by
  have hw : PL (fun q : (MI × List ℕ) × ℕ × ℕ => ΦM q.1.1) (fun q => indN q.1.2 q.2.1 q.2.2)
      (encPair (encPair encMI (encList Turing.MultiTapeTM.encNat)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat := by
    have hA : PL (fun q : (MI × List ℕ) × ℕ × ℕ => ΦM q.1.1) (fun q => q.1.2)
        (encPair (encPair encMI (encList Turing.MultiTapeTM.encNat)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (encList Turing.MultiTapeTM.encNat) :=
      PL.snd' (PL.fst' PL.id)
    exact (PL.ite (ALG.PL.and' (ALG.PL.contains' hA (PL.fst' (PL.snd' PL.id)))
      (ALG.PL.contains' hA (PL.snd' (PL.snd' PL.id)))) (PL.const 1) (PL.const 0)).congr fun q => rfl
  exact measIncN_w (m := fun z : MI × List ℕ => z.1) (w := fun z => indN z.2)
    (fun z => ΦM z.1) (PL.fst' PL.id) hw fun _ => le_rfl
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem seedAt_w {seeds : Y → List (List (List Bool))} {φ ρ : Y → ℕ}
    (hs : PL sz seeds encY encSeeds) (hφ : PL sz φ encY Turing.MultiTapeTM.encNat) (hρ : PL sz ρ encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => seedAt (seeds y) (φ y) (ρ y)) encY eB := by
  have h1 : PL sz (fun y => (seeds y).getD (φ y) []) encY (encList eB) :=
    PL.ls (f := fun r : List (List (List Bool)) × ℕ => r.1.getD r.2 [])
      (g := fun y => (seeds y, φ y)) (K2.getD_ls []) (hs.prod hφ)
  exact PL.ls (f := fun r : List (List Bool) × ℕ => r.1.getD r.2 [])
    (g := fun y => ((seeds y).getD (φ y) [], ρ y)) (K2.getD_ls []) (h1.prod hρ)
theorem dropTake_ls : LS (fun q : List Bool × ℕ × ℕ => (q.1.drop q.2.1).take q.2.2)
    (encPair eB (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) eB := by
  let E := encPair eB (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  have hb : LS (fun q : List Bool × ℕ × ℕ => q.1) E eB := LS.fst
  have hlen : LS (fun q : List Bool × ℕ × ℕ => q.1.length) E Turing.MultiTapeTM.encNat := FLOW.LS.length.comp hb
  have hk : LS (fun q : List Bool × ℕ × ℕ => min q.2.1 q.1.length) E Turing.MultiTapeTM.encNat :=
    (LS.ite (LS.le' (LS.fst.comp LS.snd) hlen) (LS.fst.comp LS.snd) hlen).congr fun q => by
      simp only [decide_eq_true_eq]; split_ifs with h <;> omega
  have hkU : LS (fun q : List Bool × ℕ × ℕ => min q.2.1 q.1.length) E encUnary := by
    have h := PL.natToUnary.comp (sz := fun _ : List Bool × ℕ × ℕ => 0)
      (PL.of_LS hk) ⟨1, fun q => by
        have : min q.2.1 q.1.length ≤ (E q).length := by
          have : q.1.length ≤ (E q).length := by
            simp only [E, length_encPair, length_eB]; omega
          omega
        dsimp only; omega⟩
    exact FLOW.CS.toLS h
  have hdrop : LS (fun q : List Bool × ℕ × ℕ => q.1.drop (min q.2.1 q.1.length)) E eB :=
    LS.drop.comp (hb.prod hkU)
  have hS : LS (fun q : List Bool × ℕ × ℕ => min q.2.2 (q.1.drop (min q.2.1 q.1.length)).length) E
      Turing.MultiTapeTM.encNat :=
    (LS.ite (LS.le' (LS.snd.comp LS.snd) (FLOW.LS.length.comp hdrop)) (LS.snd.comp LS.snd)
      (FLOW.LS.length.comp hdrop)).congr fun q => by
      simp only [decide_eq_true_eq]; split_ifs with h <;> omega
  have hSU : LS (fun q : List Bool × ℕ × ℕ => min q.2.2 (q.1.drop (min q.2.1 q.1.length)).length) E
      encUnary := by
    have h := PL.natToUnary.comp (sz := fun _ : List Bool × ℕ × ℕ => 0)
      (PL.of_LS hS) ⟨1, fun q => by
        have : (q.1.drop (min q.2.1 q.1.length)).length ≤ (E q).length := by
          simp only [E, length_encPair, length_eB, List.length_drop]; omega
        have : min q.2.2 (q.1.drop (min q.2.1 q.1.length)).length ≤ (E q).length := by omega
        dsimp only; omega⟩
    exact FLOW.CS.toLS h
  refine (LS.take.comp (hdrop.prod hSU)).congr fun q => ?_
  have e1 : q.1.drop (min q.2.1 q.1.length) = q.1.drop q.2.1 := by
    rcases le_total q.2.1 q.1.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
  simp only [e1]
  rcases le_total q.2.2 (q.1.drop q.2.1).length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_length, List.take_of_length_le h]
abbrev CI := ℕ × ℕ × ℕ × List Bool
abbrev encCI : CI ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat eB))
def ΦC (x : CI) : ℕ :=
  (x.1 + 1) * ((Turing.MultiTapeTM.encNat x.1).length + 1) + (x.2.1 + 1) * ((Turing.MultiTapeTM.encNat x.2.1).length + 1) +
    14 * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1))
theorem length_take_eB (l : List Bool) (S : ℕ) : (eB (l.take S)).length ≤ 3 * S := by
  rw [length_eB]; have := List.length_take_le S l; omega
theorem cutSeeds_pl : PL ΦC (fun x : CI => cutSeeds x.1 x.2.1 x.2.2.1 x.2.2.2) encCI encSeeds := by
  have hL : PL ΦC (fun x : CI => x.1) encCI Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hB : PL ΦC (fun x : CI => x.2.1) encCI Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
  have hrL : PL ΦC (fun x : CI => List.range x.1) encCI (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hL ⟨1, fun x => by simp only [ΦC, encNat_apply]; omega⟩
  let S2 : CI × ℕ → ℕ := fun q => ΦC q.1
  have hx2 : PL S2 (fun q : CI × ℕ => q.1) (encPair encCI Turing.MultiTapeTM.encNat) encCI := PL.fst' PL.id
  have hrB : PL S2 (fun q : CI × ℕ => List.range q.1.2.1) (encPair encCI Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range (PL.fst' (PL.snd' hx2)) ⟨1, fun q => by simp only [S2, ΦC, encNat_apply]; omega⟩
  have hf3 : PL (fun r : (CI × ℕ) × ℕ => S2 r.1)
      (fun r => (r.1.1.2.2.2.drop ((r.1.2 * r.1.1.2.1 + r.2) * r.1.1.2.2.1)).take r.1.1.2.2.1)
      (encPair (encPair encCI Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) eB := by
    have hx3 : PL (fun r : (CI × ℕ) × ℕ => S2 r.1) (fun r => r.1.1) (encPair (encPair encCI Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
        encCI := PL.fst' (PL.fst' PL.id)
    have hk : PL (fun r : (CI × ℕ) × ℕ => S2 r.1) (fun r => (r.1.2 * r.1.1.2.1 + r.2) * r.1.1.2.2.1)
        (encPair (encPair encCI Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
      ALG.PL.natMul' (ALG.PL.natAdd' (ALG.PL.natMul' (PL.snd' (PL.fst' PL.id)) (PL.fst' (PL.snd' hx3)))
        (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' hx3)))
    exact PL.ls (f := fun q : List Bool × ℕ × ℕ => (q.1.drop q.2.1).take q.2.2)
      (g := fun r : (CI × ℕ) × ℕ => (r.1.1.2.2.2, (r.1.2 * r.1.1.2.1 + r.2) * r.1.1.2.2.1, r.1.1.2.2.1))
      dropTake_ls ((PL.snd' (PL.snd' (PL.snd' hx3))).prod (hk.prod (PL.fst' (PL.snd' (PL.snd' hx3)))))
  have hf2 : PL S2 (fun q : CI × ℕ => (List.range q.1.2.1).map fun ρ =>
      (q.1.2.2.2.drop ((q.2 * q.1.2.1 + ρ) * q.1.2.2.1)).take q.1.2.2.1) (encPair encCI Turing.MultiTapeTM.encNat)
      (encList eB) := by
    refine ALG.PL.mapW (f := fun q ρ => (q.1.2.2.2.drop ((q.2 * q.1.2.1 + ρ) * q.1.2.2.1)).take q.1.2.2.1)
      hrB hf3 ⟨1, fun q => ?_⟩
    have := length_encList_le eB ((List.range q.1.2.1).map fun ρ =>
      (q.1.2.2.2.drop ((q.2 * q.1.2.1 + ρ) * q.1.2.2.1)).take q.1.2.2.1) (b := 3 * q.1.2.2.1)
      (fun t ht => by
        obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
        exact length_take_eB _ _)
    simp only [List.length_map, List.length_range] at this
    have h2 : q.1.2.1 * (2 * (3 * q.1.2.2.1) + 1) ≤ 14 * ((q.1.1 + 1) * (q.1.2.1 + 1) * (q.1.2.2.1 + 1)) := by
      nlinarith
    simp only [S2, ΦC]
    omega
  refine (ALG.PL.mapW (f := fun x φ => (List.range x.2.1).map fun ρ =>
      (x.2.2.2.drop ((φ * x.2.1 + ρ) * x.2.2.1)).take x.2.2.1) hrL hf2 ⟨1, fun x => ?_⟩).congr
    fun x => rfl
  have := length_encList_le (encList eB) ((List.range x.1).map fun φ => (List.range x.2.1).map fun ρ =>
      (x.2.2.2.drop ((φ * x.2.1 + ρ) * x.2.2.1)).take x.2.2.1) (b := x.2.1 * (2 * (3 * x.2.2.1) + 1))
    (fun t ht => by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.1 ht
      have := length_encList_le eB ((List.range x.2.1).map fun ρ =>
        (x.2.2.2.drop ((φ * x.2.1 + ρ) * x.2.2.1)).take x.2.2.1) (b := 3 * x.2.2.1)
        (fun t ht => by
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
          exact length_take_eB _ _)
      simpa using this)
  simp only [List.length_map, List.length_range] at this
  have h2 : x.1 * (2 * (x.2.1 * (2 * (3 * x.2.2.1) + 1)) + 1) ≤
      14 * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) := by nlinarith
  simp only [ΦC]
  omega
end HypRecov.IMPL.AGM

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.AGM
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.GF HypRecov.AGM
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem length_measN_le (p l N : ℕ) (s : List Bool) (x : ℕ → ℕ) (j : ℕ) :
    (encT3 (measN p l N s x j)).length ≤ 5 * (Turing.MultiTapeTM.encNat p).length + 2 :=
  foldl_measTerm_bound p l s x j _ _ (length_encT3_zero p)
theorem vb_row (dd P : ℕ) : (dd + 1) * (2 * (5 * P + 2) + 1) ≤ 10 * ((dd + 2) * (P + 2)) := by
  nlinarith
theorem vb_mid (B dd P : ℕ) :
    B * (2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1) ≤ 21 * ((B + 1) * ((dd + 2) * (P + 2))) := by
  have h := vb_row dd P
  have h1 : 1 ≤ (dd + 2) * (P + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1 ≤ 21 * ((dd + 2) * (P + 2)) := by omega
  calc B * (2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1) ≤ B * (21 * ((dd + 2) * (P + 2))) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ (B + 1) * (21 * ((dd + 2) * (P + 2))) := Nat.mul_le_mul_right _ (by omega)
    _ = 21 * ((B + 1) * ((dd + 2) * (P + 2))) := by ring
theorem vb_top (L B dd P : ℕ) :
    L * (2 * (B * (2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1)) + 1) ≤
      64 * ((L + 1) * (B + 1) * (dd + 2) * (P + 2)) := by
  have h := vb_mid B dd P
  have h1 : 1 ≤ (B + 1) * ((dd + 2) * (P + 2)) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 2 * (B * (2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1)) + 1 ≤
      43 * ((B + 1) * ((dd + 2) * (P + 2))) := by omega
  calc L * (2 * (B * (2 * ((dd + 1) * (2 * (5 * P + 2) + 1)) + 1)) + 1)
      ≤ L * (43 * ((B + 1) * ((dd + 2) * (P + 2)))) := Nat.mul_le_mul_left _ h2
    _ ≤ (L + 1) * (64 * ((B + 1) * ((dd + 2) * (P + 2)))) := Nat.mul_le_mul (by omega) (by omega)
    _ = 64 * ((L + 1) * (B + 1) * (dd + 2) * (P + 2)) := by ring
def VB (p n l L B : ℕ) : ℕ :=
  wG l + n + (L + 1) * (L.bits.length + 1) + (B + 1) * (B.bits.length + 1) +
    (d l + 2) * ((d l + 1).bits.length + 1) + 64 * ((L + 1) * (B + 1) * (d l + 2) * ((Turing.MultiTapeTM.encNat p).length + 2))
theorem vertexRegsN_w [Inhabited Y] {p n l L B a : Y → ℕ} {U : Y → List ℕ} {w : Y → ℕ → ℕ → ℕ}
    {seeds : Y → List (List (List Bool))}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hl : PL sz l encY Turing.MultiTapeTM.encNat)
    (hL : PL sz L encY Turing.MultiTapeTM.encNat) (hB : PL sz B encY Turing.MultiTapeTM.encNat) (ha : PL sz a encY Turing.MultiTapeTM.encNat)
    (hU : PL sz U encY (encList Turing.MultiTapeTM.encNat)) (hs : PL sz seeds encY encSeeds)
    (hw : PL (fun q : Y × ℕ × ℕ => sz q.1) (fun q => w q.1 q.2.1 q.2.2)
      (encPair encY (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat)
    (hb : ∀ y, VB (p y) (n y) (l y) (L y) (B y) ≤ sz y) :
    PL sz (fun y => vertexRegsN (p y) (n y) (l y) (L y) (B y) (U y) (w y) (seeds y) (a y)) encY
      encRegs := by
  have hy3 : PL (fun r : ((Y × ℕ) × ℕ) × ℕ => sz r.1.1.1) (fun r : (((Y × ℕ) × ℕ) × ℕ) => r.1.1.1) (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY := PL.fst' (PL.fst' (PL.fst' PL.id))
  have hm : PL (fun r : ((Y × ℕ) × ℕ) × ℕ => sz r.1.1.1) (fun r : (((Y × ℕ) × ℕ) × ℕ) => measN (p r.1.1.1) (l r.1.1.1) (n r.1.1.1 * n r.1.1.1)
      (seedAt (seeds r.1.1.1) r.1.1.2 r.1.2) (incN (p r.1.1.1) (n r.1.1.1) (U r.1.1.1) (w r.1.1.1)
        (a r.1.1.1)) r.2) (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encT3 := by
    let S4 : (((Y × ℕ) × ℕ) × ℕ) × ℕ → ℕ := fun r => sz r.1.1.1.1
    have hy4 : PL S4 (fun r : (((Y × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1) (encPair (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY := hy3.comp_le
      (PL.fst' PL.id) fun _ => le_rfl
    have hw4 : PL (fun r : ((((Y × ℕ) × ℕ) × ℕ) × ℕ) × ℕ × ℕ => S4 r.1) (fun r => w r.1.1.1.1.1 r.2.1 r.2.2)
        (encPair (encPair (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
      hw.comp_le (g := fun r : ((((Y × ℕ) × ℕ) × ℕ) × ℕ) × ℕ × ℕ => (r.1.1.1.1.1, r.2))
        ((hy4.comp_le (PL.fst' PL.id) fun _ => le_rfl).prod (PL.snd' PL.id)) fun _ => le_rfl
    have hx : PL S4 (fun r : (((Y × ℕ) × ℕ) × ℕ) × ℕ => incN (p r.1.1.1.1) (n r.1.1.1.1) (U r.1.1.1.1) (w r.1.1.1.1)
        (a r.1.1.1.1) r.2) (encPair (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
      incN_w (hp.comp_le hy4 fun _ => le_rfl) (hn.comp_le hy4 fun _ => le_rfl)
        (hU.comp_le hy4 fun _ => le_rfl) (ha.comp_le hy4 fun _ => le_rfl) (PL.snd' PL.id) hw4
    have hsd : PL (fun r : ((Y × ℕ) × ℕ) × ℕ => sz r.1.1.1) (fun r : (((Y × ℕ) × ℕ) × ℕ) => seedAt (seeds r.1.1.1) r.1.1.2 r.1.2) (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) eB :=
      seedAt_w (hs.comp_le hy3 fun _ => le_rfl) (PL.snd' (PL.fst' (PL.fst' PL.id)))
        (PL.snd' (PL.fst' PL.id))
    have hN : PL (fun r : ((Y × ℕ) × ℕ) × ℕ => sz r.1.1.1) (fun r : (((Y × ℕ) × ℕ) × ℕ) => n r.1.1.1 * n r.1.1.1) (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
      ALG.PL.natMul' (hn.comp_le hy3 fun _ => le_rfl) (hn.comp_le hy3 fun _ => le_rfl)
    exact measN_w (x := fun r : (((Y × ℕ) × ℕ) × ℕ) => incN (p r.1.1.1) (n r.1.1.1) (U r.1.1.1) (w r.1.1.1) (a r.1.1.1))
      (hp.comp_le hy3 fun _ => le_rfl) (hl.comp_le hy3 fun _ => le_rfl) hN hsd (PL.snd' PL.id) hx
      (fun r => by have := hb r.1.1.1; simp only [VB] at this ⊢; omega)
      (fun r => by
        have := hb r.1.1.1; simp only [VB] at this ⊢
        have : n r.1.1.1 ≤ sz r.1.1.1 := by omega
        nlinarith)
  have hy2 : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ => r.1.1) (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encY :=
    PL.fst' (PL.fst' PL.id)
  have hd2 : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ => d (l r.1.1) + 1) (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
      Turing.MultiTapeTM.encNat :=
    PL.ls (f := fun k : ℕ => k + 1) (LS.add' LS.natOfUnary (LS.const 1))
      (PL.dU.comp_le (hl.comp_le hy2 fun _ => le_rfl) fun r => by
        have := hb r.1.1; simp only [VB] at this ⊢; omega)
  have hrj : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ => List.range (d (l r.1.1) + 1))
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hd2 ⟨1, fun r => by
      have := hb r.1.1; simp only [VB] at this ⊢
      have e : d (l r.1.1) + 1 + 1 = d (l r.1.1) + 2 := rfl
      rw [e]; omega⟩
  have h2 : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ => (List.range (d (l r.1.1) + 1)).map fun j =>
      measN (p r.1.1) (l r.1.1) (n r.1.1 * n r.1.1) (seedAt (seeds r.1.1) r.1.2 r.2)
        (incN (p r.1.1) (n r.1.1) (U r.1.1) (w r.1.1) (a r.1.1)) j)
      (encPair (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) (encList encT3) := by
    refine ALG.PL.mapW (list := fun r : (Y × ℕ) × ℕ => List.range (d (l r.1.1) + 1))
      (f := fun r j => measN (p r.1.1) (l r.1.1) (n r.1.1 * n r.1.1)
      (seedAt (seeds r.1.1) r.1.2 r.2) (incN (p r.1.1) (n r.1.1) (U r.1.1) (w r.1.1) (a r.1.1)) j)
      hrj hm ⟨1, fun r => ?_⟩
    have h1 := length_encList_le encT3 ((List.range (d (l r.1.1) + 1)).map fun j =>
      measN (p r.1.1) (l r.1.1) (n r.1.1 * n r.1.1) (seedAt (seeds r.1.1) r.1.2 r.2)
        (incN (p r.1.1) (n r.1.1) (U r.1.1) (w r.1.1) (a r.1.1)) j)
      (b := 5 * (Turing.MultiTapeTM.encNat (p r.1.1)).length + 2) (fun t ht => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
      exact length_measN_le _ _ _ _ _ _)
    simp only [List.length_map, List.length_range] at h1
    have := hb r.1.1
    simp only [VB] at this ⊢
    have : (d (l r.1.1) + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat (p r.1.1)).length + 2) + 1) ≤
        64 * ((L r.1.1 + 1) * (B r.1.1 + 1) * (d (l r.1.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1.1)).length + 2)) := by
      have h0 : (d (l r.1.1) + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat (p r.1.1)).length + 2) + 1) ≤
          64 * ((d (l r.1.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1.1)).length + 2)) := by
        have := vb_row (d (l r.1.1)) (Turing.MultiTapeTM.encNat (p r.1.1)).length; omega
      have h3 : (d (l r.1.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1.1)).length + 2) ≤
          (L r.1.1 + 1) * (B r.1.1 + 1) * (d (l r.1.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1.1)).length + 2) := by
        have : 1 ≤ (L r.1.1 + 1) * (B r.1.1 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      omega
    omega
  have hrB : PL (fun r : Y × ℕ => sz r.1) (fun r => List.range (B r.1)) (encPair encY Turing.MultiTapeTM.encNat)
      (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range (hB.comp_le (PL.fst' PL.id) fun _ => le_rfl)
      ⟨1, fun r => by have := hb r.1; simp only [VB] at this ⊢; omega⟩
  have h1c : PL (fun r : Y × ℕ => sz r.1) (fun r => (List.range (B r.1)).map fun ρ =>
      (List.range (d (l r.1) + 1)).map fun j =>
        measN (p r.1) (l r.1) (n r.1 * n r.1) (seedAt (seeds r.1) r.2 ρ)
          (incN (p r.1) (n r.1) (U r.1) (w r.1) (a r.1)) j)
      (encPair encY Turing.MultiTapeTM.encNat) (encList (encList encT3)) := by
    refine ALG.PL.mapW (list := fun r : Y × ℕ => List.range (B r.1))
      (f := fun r ρ => (List.range (d (l r.1) + 1)).map fun j =>
        measN (p r.1) (l r.1) (n r.1 * n r.1) (seedAt (seeds r.1) r.2 ρ)
          (incN (p r.1) (n r.1) (U r.1) (w r.1) (a r.1)) j) hrB h2 ⟨1, fun r => ?_⟩
    have h1 := length_encList_le (encList encT3) ((List.range (B r.1)).map fun ρ =>
      (List.range (d (l r.1) + 1)).map fun j =>
        measN (p r.1) (l r.1) (n r.1 * n r.1) (seedAt (seeds r.1) r.2 ρ)
          (incN (p r.1) (n r.1) (U r.1) (w r.1) (a r.1)) j)
      (b := (d (l r.1) + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat (p r.1)).length + 2) + 1)) (fun t ht => by
        obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
        have := length_encList_le encT3 ((List.range (d (l r.1) + 1)).map fun j =>
          measN (p r.1) (l r.1) (n r.1 * n r.1) (seedAt (seeds r.1) r.2 ρ)
            (incN (p r.1) (n r.1) (U r.1) (w r.1) (a r.1)) j)
          (b := 5 * (Turing.MultiTapeTM.encNat (p r.1)).length + 2) (fun t ht => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
            exact length_measN_le _ _ _ _ _ _)
        simpa only [List.length_map, List.length_range] using this)
    simp only [List.length_map, List.length_range] at h1
    have h3 := vb_mid (B r.1) (d (l r.1)) (Turing.MultiTapeTM.encNat (p r.1)).length
    have h4 : (B r.1 + 1) * ((d (l r.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1)).length + 2)) ≤
        (L r.1 + 1) * (B r.1 + 1) * (d (l r.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1)).length + 2) := by
      have : (B r.1 + 1) * ((d (l r.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1)).length + 2)) ≤
          (L r.1 + 1) * ((B r.1 + 1) * ((d (l r.1) + 2) * ((Turing.MultiTapeTM.encNat (p r.1)).length + 2))) :=
        Nat.le_mul_of_pos_left _ (by omega)
      simpa only [Nat.mul_assoc] using this
    have := hb r.1
    simp only [VB] at this ⊢
    omega
  have hrL : PL sz (fun y => List.range (L y)) encY (encList Turing.MultiTapeTM.encNat) :=
    FLOW.CS.range hL ⟨1, fun y => by have := hb y; simp only [VB] at this ⊢; omega⟩
  refine (ALG.PL.mapW (list := fun y => List.range (L y))
    (f := fun y φ => (List.range (B y)).map fun ρ => (List.range (d (l y) + 1)).map fun j =>
        measN (p y) (l y) (n y * n y) (seedAt (seeds y) φ ρ) (incN (p y) (n y) (U y) (w y) (a y)) j)
    hrL h1c ⟨1, fun y => ?_⟩).congr fun y => rfl
  have h1 := length_encList_le (encList (encList encT3)) (vertexRegsN (p y) (n y) (l y) (L y) (B y)
      (U y) (w y) (seeds y) (a y))
    (b := B y * (2 * ((d (l y) + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat (p y)).length + 2) + 1)) + 1)) (fun t ht => by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.1 ht
      have := length_encList_le (encList encT3) ((List.range (B y)).map fun ρ =>
        (List.range (d (l y) + 1)).map fun j =>
          measN (p y) (l y) (n y * n y) (seedAt (seeds y) φ ρ) (incN (p y) (n y) (U y) (w y) (a y)) j)
        (b := (d (l y) + 1) * (2 * (5 * (Turing.MultiTapeTM.encNat (p y)).length + 2) + 1)) (fun t ht => by
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
          have := length_encList_le encT3 ((List.range (d (l y) + 1)).map fun j =>
            measN (p y) (l y) (n y * n y) (seedAt (seeds y) φ ρ) (incN (p y) (n y) (U y) (w y) (a y)) j)
            (b := 5 * (Turing.MultiTapeTM.encNat (p y)).length + 2) (fun t ht => by
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
              exact length_measN_le _ _ _ _ _ _)
          simpa only [List.length_map, List.length_range] using this)
      simpa only [List.length_map, List.length_range] using this)
  simp only [vertexRegsN, List.length_map, List.length_range] at h1
  have h3 := vb_top (L y) (B y) (d (l y)) (Turing.MultiTapeTM.encNat (p y)).length
  have := hb y
  simp only [VB] at this ⊢
  omega
end HypRecov.IMPL.AGM

end


