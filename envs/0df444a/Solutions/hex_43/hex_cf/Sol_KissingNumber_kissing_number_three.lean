-- Prove2me | solution 1 for KissingNumber.kissing_number_three
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T10:51:13.321141+00:00
-- url     : https://prove2.me/submissions/d3929ef9-8251-4ba7-ab4a-ba1a4bb566ca

import Definitions.hex_77.hex_0a.Def_KissingNumber

/-!
The analytic bound and cuboctahedral construction are adapted from Marek
Wrzos, kissing-number-lean, revision 2e403b0d1afe. This version combines
the Basic, Musin, and Cuboctahedron modules and adds an adapter for the
Prove2Me statement. The Gram-block equalities use normalization of rational polynomials checked by Lean.

https://github.com/Pendzoncymisio/kissing-number-lean/tree/2e403b0d1afe
-/

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


/- The four-point cap bound is verified using an integer certificate on the ordered
unit simplex. Each leaf polynomial has nonnegative coefficients. Kernel computation
checks each bisection identity, and the lemmas below transfer positivity to the parent. -/

namespace SimplexCertificate

abbrev Vertex := Fin 5
abbrev Point := Vertex → ℝ
abbrev Powers := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Term := Powers × ℤ
abbrev Polynomial := List Term

def Powers.ofFn (p : Vertex → ℕ) : Powers := (p 0, p 1, p 2, p 3, p 4)

def Powers.get (p : Powers) (i : Vertex) : ℕ :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ => p.2.2.2.2

@[simp] theorem Powers.get_ofFn (p : Vertex → ℕ) (i : Vertex) :
    (Powers.ofFn p).get i = p i := by
  fin_cases i <;> rfl

def Powers.key (p : Powers) : ℕ :=
  (((p.1 * 8 + p.2.1) * 8 + p.2.2.1) * 8 + p.2.2.2.1) * 8 + p.2.2.2.2

def Powers.shift (e : Powers) (a b : Vertex) (k : ℕ) : Powers :=
  Powers.ofFn (fun i => if i = a then e.get i - k else if i = b then e.get i + k else e.get i)

noncomputable def blend (x : Point) (a b : Vertex) : Point :=
  fun i => if i = a then x a + x b / 2 else if i = b then x b / 2 else x i

noncomputable def monomial (e : Powers) (x : Point) : ℝ :=
  ∏ i, x i ^ e.get i

noncomputable def termValue (t : Term) (x : Point) : ℝ :=
  (t.2 : ℝ) * monomial t.1 x

noncomputable def eval (p : Polynomial) (x : Point) : ℝ := (p.map (termValue · x)).sum

def splitTerm (a b : Vertex) (p : Term) : Polynomial :=
  (List.range (p.1.get a + 1)).map fun k =>
    (p.1.shift a b k, p.2 * (↑((p.1.get a).choose k * 2 ^ (5 - (p.1.get b + k)))))

private theorem eval_cons (t : Term) (p : Polynomial) (x : Point) :
    eval (t :: p) x = termValue t x + eval p x := rfl

private theorem eval_append (p q : Polynomial) (x : Point) :
    eval (p ++ q) x = eval p x + eval q x := by
  simp [eval]

private theorem monomial_factor (e : Powers) (x : Point) {a b : Vertex} (hab : a ≠ b) :
    monomial e x =
      x a ^ e.get a * x b ^ e.get b *
        ∏ i ∈ (Finset.univ.erase a).erase b, x i ^ e.get i := by
  have ha : a ∈ (Finset.univ : Finset Vertex) := Finset.mem_univ _
  have hb : b ∈ (Finset.univ : Finset Vertex).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb, mul_assoc]

private theorem pow_sub_two (n : ℕ) (hn : n ≤ 5) :
    (2 : ℝ) ^ (5 - n) = 32 / 2 ^ n := by
  apply (eq_div_iff (pow_ne_zero n (by norm_num))).mpr
  rw [← pow_add, Nat.sub_add_cancel hn]
  norm_num

private theorem sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem eval_splitTerm (a b : Vertex) (hab : a ≠ b) (p : Term)
    (hdeg : p.1.get a + p.1.get b ≤ 5) (x : Point) :
    eval (splitTerm a b p) x = 32 * termValue p (blend x a b) := by
  unfold splitTerm eval
  rw [List.map_map, sum_range, termValue, monomial_factor p.1 _ hab]
  simp only [blend, ↓reduceIte, if_neg hab.symm]
  nth_rw 1 [add_comm (x a) (x b / 2)]
  rw [add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ p.1.get a := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdeg' : p.1.get b + k ≤ 5 := by omega
  simp only [Function.comp_apply, termValue, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
  rw [monomial_factor _ _ hab]
  simp only [Powers.shift, Powers.get_ofFn, ↓reduceIte, if_neg hab.symm]
  simp only [pow_sub_two _ hdeg', div_pow, pow_add]
  have hprod :
      (∏ i ∈ (Finset.univ.erase a).erase b,
        x i ^ (if i = a then p.1.get i - k else if i = b then p.1.get i + k else p.1.get i)) =
      ∏ i ∈ (Finset.univ.erase a).erase b,
        (if i = a then x a + x b / 2 else if i = b then x b / 2 else x i) ^ p.1.get i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hib := Finset.ne_of_mem_erase hi
    have hia := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [hib, hia]
  rw [hprod]
  have hB : 2 ^ (p.1.get b) ≠ (0 : ℝ) := by positivity
  have hK : 2 ^ k ≠ (0 : ℝ) := by positivity
  field_simp

end SimplexCertificate

namespace SimplexCertificate

open scoped Polynomial

def codeKey (p : Powers) : ℕ :=
  p.1 + 6 * p.2.1 + 36 * p.2.2.1 + 216 * p.2.2.2.1

def degree (p : Powers) : ℕ :=
  p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2

def decode (k : ℕ) : Powers :=
  (k % 6, k / 6 % 6, k / 36 % 6, k / 216 % 6,
    5 - (k % 6 + k / 6 % 6 + k / 36 % 6 + k / 216 % 6))

private theorem decode_key (e : Powers) (he : degree e = 5) : decode (codeKey e) = e := by
  rcases e with ⟨a, b, c, d, f⟩
  simp only [degree] at he
  let k := codeKey (a, b, c, d, f)
  have eK : k = a + 6 * b + 36 * c + 216 * d := rfl
  have ha : k % 6 = a := by omega
  have hb : k / 6 = b + 6 * c + 36 * d := by omega
  have hc : k / 36 = c + 6 * d := by omega
  have hd : k / 216 = d := by omega
  have hB : (b + 6 * c + 36 * d) % 6 = b := by omega
  have hC : (c + 6 * d) % 6 = c := by omega
  have hD : d % 6 = d := by omega
  change decode k = _
  rw [decode, ha, hb, hc, hd, hB, hC, hD]
  congr
  omega

def pack (p : Polynomial) : ℤ :=
  (p.map fun t => t.2 * 2 ^ (128 * codeKey t.1)).sum

def mass (p : Polynomial) : ℕ :=
  (p.map fun t => t.2.natAbs).sum

def splitRaw (a b : Vertex) (p : Polynomial) : Polynomial :=
  p.flatMap (splitTerm a b)

noncomputable def asUnivariate : Polynomial → ℤ[X]
  | [] => 0
  | t :: ts => _root_.Polynomial.monomial (codeKey t.1) t.2 + asUnivariate ts

noncomputable def decoded (q : ℤ[X]) (x : Point) : ℝ :=
  q.sum (fun k c => (c : ℝ) * monomial (decode k) x)

private theorem decoded_asUnivariate (p : Polynomial)
    (hp : ∀ t ∈ p, degree t.1 = 5) (x : Point) : decoded (asUnivariate p) x = eval p x := by
  induction p with
  | nil => simp [asUnivariate, decoded, eval, _root_.Polynomial.sum_zero_index]
  | cons t ts ih =>
    have hts := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    rw [asUnivariate, eval_cons, decoded, _root_.Polynomial.sum_add_index]
    · rw [_root_.Polynomial.sum_monomial_index _ _ (by simp), ← decoded, hts,
        decode_key t.1 (hp t List.mem_cons_self)]
      rfl
    · simp
    · intro _ r s
      simp [add_mul]

private theorem eval_asUnivariate (p : Polynomial) :
    (asUnivariate p).eval ((2 : ℤ) ^ 128) = pack p := by
  induction p with
  | nil => simp [asUnivariate, pack]
  | cons t ts ih =>
    rw [asUnivariate, _root_.Polynomial.eval_add, _root_.Polynomial.eval_monomial, ih, ← pow_mul]
    rfl

private theorem coeff_le_mass (p : Polynomial) (i : ℕ) :
    ((asUnivariate p).coeff i).natAbs ≤ mass p := by
  induction p with
  | nil => simp [asUnivariate, mass]
  | cons t ts ih =>
    rw [asUnivariate, _root_.Polynomial.coeff_add, _root_.Polynomial.coeff_monomial]
    have hm : mass (t :: ts) = t.2.natAbs + mass ts := rfl
    rw [hm]
    split
    · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    · simpa using ih.trans (Nat.le_add_left _ _)

private theorem integral_eval_injective_on_bounds (r : ℤ[X]) (base : ℤ) (hb : 0 < base)
    (heval : r.eval base = 0) (hcoeff : ∀ i, |r.coeff i| < base) : r = 0 := by
  revert heval hcoeff
  refine _root_.Polynomial.recOnHorner (M := fun r =>
    r.eval base = 0 → (∀ i, |r.coeff i| < base) → r = 0) r ?_ ?_ ?_
  · simp
  · intro p c hp hc ih heval hcoeff
    have h0 : |c| < base := by simpa [hp] using hcoeff 0
    have hd : p.divX * _root_.Polynomial.X = p := by
      simpa [hp] using _root_.Polynomial.divX_mul_X_add p
    have hf : p.eval base = p.divX.eval base * base := by
      conv_lhs => rw [← hd]
      rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_X]
    have h1 : c = -p.divX.eval base * base := by
      rw [_root_.Polynomial.eval_add, _root_.Polynomial.eval_C, hf] at heval
      linarith
    have h2 : 1 ≤ |-p.divX.eval base| := by
      have hn : -p.divX.eval base ≠ 0 := by
        intro h
        exact hc (by simpa [h] using h1)
      have ht := abs_pos.mpr hn
      omega
    have h3 : base ≤ |c| := by
      rw [h1, abs_mul, abs_of_pos hb]
      simpa using mul_le_mul_of_nonneg_right h2 hb.le
    exact (not_le_of_gt h0 h3).elim
  · intro p hp ih heval hcoeff
    have he : p.eval base = 0 := by simpa [hb.ne'] using heval
    have hc : ∀ i, |p.coeff i| < base := by
      intro i
      simpa only [_root_.Polynomial.coeff_mul_X] using hcoeff (i + 1)
    rw [ih he hc, zero_mul]

theorem eval_eq_of_pack (p q : Polynomial)
    (hp : ∀ t ∈ p, degree t.1 = 5) (hq : ∀ t ∈ q, degree t.1 = 5)
    (hb : mass p + mass q < 2 ^ 128) (he : pack p = pack q) (x : Point) :
    eval p x = eval q x := by
  have ev : ((asUnivariate p) - asUnivariate q).eval ((2 : ℤ) ^ 128) = 0 := by
    rw [_root_.Polynomial.eval_sub, eval_asUnivariate, eval_asUnivariate, he, sub_self]
  have cb (i : ℕ) : |((asUnivariate p) - asUnivariate q).coeff i| < (2 : ℤ) ^ 128 := by
    rw [_root_.Polynomial.coeff_sub, Int.abs_eq_natAbs]
    have hs := Int.natAbs_sub_le ((asUnivariate p).coeff i) ((asUnivariate q).coeff i)
    exact_mod_cast (hs.trans (Nat.add_le_add (coeff_le_mass p i) (coeff_le_mass q i))).trans_lt hb
  have hz := integral_eval_injective_on_bounds _ _ (by norm_num) ev cb
  have heq := sub_eq_zero.mp hz
  rw [← decoded_asUnivariate p hp x, ← decoded_asUnivariate q hq x, heq]

theorem eval_splitRaw (a b : Vertex) (hab : a ≠ b) (p : Polynomial)
    (hdeg : ∀ t ∈ p, t.1.get a + t.1.get b ≤ 5) (x : Point) :
    eval (splitRaw a b p) x = 32 * eval p (blend x a b) := by
  rw [splitRaw]
  induction p with
  | nil => simp [eval]
  | cons t ts ih =>
    rw [List.flatMap_cons, eval_append, eval_splitTerm a b hab t (hdeg t List.mem_cons_self),
      ih (fun u hu => hdeg u (List.mem_cons_of_mem _ hu)), eval_cons, mul_add]

private theorem sum_get_eq_degree (t : Powers) :
    (∑ i : Vertex, t.get i) = degree t := by
  rw [Fin.sum_univ_five]
  rfl

private theorem sum_pair (f : Vertex → ℕ) {a b : Vertex} (hab : a ≠ b) :
    (∑ i, f i) = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
  have ha : a ∈ (Finset.univ : Finset Vertex) := Finset.mem_univ _
  have hb : b ∈ (Finset.univ : Finset Vertex).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]

theorem degree_shift (t : Powers) (a b : Vertex) (h : a ≠ b) (k : ℕ) (hk : k ≤ t.get a) :
    degree (t.shift a b k) = degree t := by
  rw [← sum_get_eq_degree, ← sum_get_eq_degree, sum_pair (fun i => (t.shift a b k).get i) h,
    sum_pair (fun i => t.get i) h]
  simp only [Powers.shift, Powers.get_ofFn, ↓reduceIte, if_neg h.symm]
  have hs :
      (∑ i ∈ (Finset.univ.erase a).erase b,
        (if i = a then t.get i - k else if i = b then t.get i + k else t.get i)) =
        ∑ i ∈ (Finset.univ.erase a).erase b, t.get i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib := Finset.ne_of_mem_erase hi
    have hia := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [hib, hia]
  rw [hs]
  omega

theorem splitRaw_homogeneous (p : Polynomial) (a b : Vertex) (hab : a ≠ b)
    (hp : ∀ t ∈ p, degree t.1 = 5) : ∀ t ∈ splitRaw a b p, degree t.1 = 5 := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨s, hs, ht⟩
  rcases List.mem_map.mp ht with ⟨k, hk, rfl⟩
  have hk' : k ≤ s.1.get a := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  exact (degree_shift s.1 a b hab k hk').trans (hp s hs)

theorem summed_exponents_le_five {p : Polynomial} (hp : ∀ t ∈ p, degree t.1 = 5)
    {a b : Vertex} (hab : a ≠ b) : ∀ t ∈ p, t.1.get a + t.1.get b ≤ 5 := by
  intro t ht
  have hh := sum_pair (fun i => t.1.get i) hab
  rw [sum_get_eq_degree, hp t ht] at hh
  omega

theorem splitRaw_nonnegative (a b : Vertex) (hab : a ≠ b) (p : Polynomial)
    (hdegAB : ∀ t ∈ p, t.1.get a + t.1.get b ≤ 5)
    (hdegBA : ∀ t ∈ p, t.1.get b + t.1.get a ≤ 5)
    (ha : ∀ x : Point, (∀ i, 0 ≤ x i) → 0 ≤ eval (splitRaw a b p) x)
    (hb : ∀ x : Point, (∀ i, 0 ≤ x i) → 0 ≤ eval (splitRaw b a p) x)
    (x : Point) (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval p x := by
  by_cases h : x b ≤ x a
  · let y : Point := fun i => if i = a then x a - x b else if i = b then 2 * x b else x i
    have hy (i) : 0 ≤ y i := by
      dsimp only [y]
      split
      · exact sub_nonneg.mpr h
      split
      · exact mul_nonneg (by norm_num) (hx b)
      · exact hx i
    have hxy : blend y a b = x := by
      funext i
      by_cases hia : i = a
      · subst i
        simp [blend, y, hab.symm]
      by_cases hib : i = b
      · subst i
        simp [blend, y, hab.symm]
      · simp [blend, y, hia, hib]
    have hp := ha y hy
    rw [eval_splitRaw a b hab p hdegAB, hxy] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)
  · let y : Point := fun i => if i = b then x b - x a else if i = a then 2 * x a else x i
    have hy (i) : 0 ≤ y i := by
      dsimp only [y]
      split
      · exact sub_nonneg.mpr (le_of_not_ge h)
      split
      · exact mul_nonneg (by norm_num) (hx a)
      · exact hx i
    have hxy : blend y b a = x := by
      funext i
      by_cases hib : i = b
      · subst i
        simp [blend, y, hab]
      by_cases hia : i = a
      · subst i
        simp [blend, y, hab]
      · simp [blend, y, hia, hib]
    have hp := hb y hy
    rw [eval_splitRaw b a hab.symm p hdegBA, hxy] at hp
    exact nonneg_of_mul_nonneg_right hp (by norm_num)

theorem eval_nonnegative (p : Polynomial) (hc : ∀ t ∈ p, 0 ≤ t.2)
    (x : Point) (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval p x := by
  induction p with
  | nil => simp [eval]
  | cons t ts ih =>
    rw [eval_cons]
    have ht : 0 ≤ (t.2 : ℝ) := by exact_mod_cast hc t List.mem_cons_self
    exact add_nonneg (mul_nonneg ht (Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _)))
      (ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)))

end SimplexCertificate

namespace SimplexCertificate

set_option maxRecDepth 40000

set_option maxHeartbeats 12000000

private noncomputable def polynomial0 : Polynomial := [
  ((0, 0, 0, 0, 5), 299434240000000000),
  ((0, 0, 0, 1, 4), 1089841865700000000),
  ((0, 0, 0, 2, 3), 1850549740707000000),
  ((0, 0, 0, 3, 2), 1517365713933580000),
  ((0, 0, 0, 4, 1), 673609645057617200),
  ((0, 0, 0, 5, 0), 126136442067362297),
  ((0, 0, 1, 0, 4), 682512531400000000),
  ((0, 0, 1, 1, 3), 2303772464214000000),
  ((0, 0, 1, 2, 2), 2705927156000740000),
  ((0, 0, 1, 3, 1), 1572624483030468800),
  ((0, 0, 1, 4, 0), 364468876036811485),
  ((0, 0, 2, 0, 3), 938747401414000000),
  ((0, 0, 2, 1, 2), 2218166263921740000),
  ((0, 0, 2, 2, 1), 1965704212466703200),
  ((0, 0, 2, 3, 0), 611972221380622970),
  ((0, 0, 3, 0, 2), 540030107867160000),
  ((0, 0, 3, 1, 1), 936686288097628800),
  ((0, 0, 3, 2, 0), 427612194607202970),
  ((0, 0, 4, 0, 1), 198328090115234400),
  ((0, 0, 4, 1, 0), 174260655394428685),
  ((0, 0, 5, 0, 0), 30038644134724594),
  ((0, 1, 0, 0, 4), 275183197100000000),
  ((0, 1, 0, 1, 3), 906445447014000000),
  ((0, 1, 0, 2, 2), 859757170200740000),
  ((0, 1, 0, 3, 1), 450810385830468800),
  ((0, 1, 0, 4, 0), 98255541736811485),
  ((0, 1, 1, 0, 3), 712158105628000000),
  ((0, 1, 1, 1, 2), 1409606276243480000),
  ((0, 1, 1, 2, 1), 1209084773333406400),
  ((0, 1, 1, 3, 0), 368586345561245940),
  ((0, 1, 2, 0, 2), 341369117801480000),
  ((0, 1, 2, 1, 1), 542386132692886400),
  ((0, 1, 2, 2, 0), 222596438021608910),
  ((0, 1, 3, 0, 1), 134011343260937600),
  ((0, 1, 3, 1, 0), 85645444377714740),
  ((0, 1, 4, 0, 0), 9319886373622970),
  ((0, 2, 0, 0, 3), 258935382121000000),
  ((0, 2, 0, 1, 2), 549849106042740000),
  ((0, 2, 0, 2, 1), 532869194587703200),
  ((0, 2, 0, 3, 0), 172075262087622970),
  ((0, 2, 1, 0, 2), 322892065722480000),
  ((0, 2, 1, 1, 1), 665222948534886400),
  ((0, 2, 1, 2, 0), 317293845942608910),
  ((0, 2, 2, 0, 1), 342330882812406400),
  ((0, 2, 2, 1, 0), 302965494487572110),
  ((0, 2, 3, 0, 0), 87866702054245940),
  ((0, 3, 0, 0, 2), 31978341800740000),
  ((0, 3, 0, 1, 1), 88235835964788800),
  ((0, 3, 0, 2, 0), 39453968540782970),
  ((0, 3, 1, 0, 1), 112514988328097600),
  ((0, 3, 1, 1, 0), 88188169444874740),
  ((0, 3, 2, 0, 0), 31930675280825940),
  ((0, 4, 0, 0, 1), 34198535172851600),
  ((0, 4, 0, 1, 0), 24367100452045885),
  ((0, 4, 1, 0, 0), 14535665731240170),
  ((0, 5, 0, 0, 0), 940846202086891),
  ((1, 0, 0, 0, 4), -132146137200000000),
  ((1, 0, 0, 1, 3), -490881570186000000),
  ((1, 0, 0, 2, 2), -986412815599260000),
  ((1, 0, 0, 3, 1), -671003711369531200),
  ((1, 0, 0, 4, 0), -167957792563188515),
  ((1, 0, 1, 0, 3), -453178591572000000),
  ((1, 0, 1, 1, 2), -1617119975356520000),
  ((1, 0, 1, 2, 1), -1513238878266593600),
  ((1, 0, 1, 3, 0), -486771751638754060),
  ((1, 0, 2, 0, 2), -937352087998520000),
  ((1, 0, 2, 1, 1), -1725286598907113600),
  ((1, 0, 2, 2, 0), -837643707778391090),
  ((1, 0, 3, 0, 1), -525289673939062400),
  ((1, 0, 3, 1, 0), -525751732822285260),
  ((1, 0, 4, 0, 0), -131553447926377030),
  ((1, 1, 0, 0, 3), -415475612958000000),
  ((1, 1, 0, 1, 2), -1261414319514520000),
  ((1, 1, 0, 2, 1), -1013466622424593600),
  ((1, 1, 0, 3, 0), -301712333024754060),
  ((1, 1, 1, 0, 2), -1276401800155040000),
  ((1, 1, 1, 1, 1), -1979376766130227200),
  ((1, 1, 1, 2, 0), -887764119714782180),
  ((1, 1, 2, 0, 1), -702974965975187200),
  ((1, 1, 2, 1, 0), -652627142624855780),
  ((1, 1, 3, 0, 0), -200759773091508120),
  ((1, 2, 0, 0, 2), -645694640397780000),
  ((1, 2, 0, 1, 1), -965910143705633600),
  ((1, 2, 0, 2, 0), -435195620177651090),
  ((1, 2, 1, 0, 1), -640431006615707200),
  ((1, 2, 1, 1, 0), -593389783265375780),
  ((1, 2, 2, 0, 0), -273174279957522180),
  ((1, 3, 0, 0, 1), -104983956508593600),
  ((1, 3, 0, 1, 0), -105462775391816460),
  ((1, 3, 1, 0, 0), -105941594275039320),
  ((1, 4, 0, 0, 0), -26605103289565545),
  ((2, 0, 0, 0, 3), -188886317172000000),
  ((2, 0, 0, 1, 2), -452854331836260000),
  ((2, 0, 0, 2, 1), -256847183291296800),
  ((2, 0, 0, 3, 0), -58326457205377030),
  ((2, 0, 1, 0, 2), -339049712156520000),
  ((2, 0, 1, 1, 1), -254090167223113600),
  ((2, 0, 1, 2, 0), -50120411936391090),
  ((2, 0, 2, 0, 1), 84959544933406400),
  ((2, 0, 2, 1, 0), 136000456608572110),
  ((2, 0, 3, 0, 0), 62347122761245940),
  ((2, 1, 0, 0, 2), -225245092476780000),
  ((2, 1, 0, 1, 1), 5514032136366400),
  ((2, 1, 0, 2, 0), 74738547743348910),
  ((2, 1, 1, 0, 1), 461518249226292800),
  ((2, 1, 1, 1, 0), 556812552576624220),
  ((2, 1, 2, 0, 0), 326053427963477820),
  ((2, 2, 0, 0, 1), 458761233158109600),
  ((2, 2, 0, 1, 0), 482074004833275310),
  ((2, 2, 1, 0, 0), 505386776508441020),
  ((2, 3, 0, 0, 0), 176233182727868910),
  ((3, 0, 0, 0, 2), -37146824265680000),
  ((3, 0, 0, 1, 1), 88372743831948800),
  ((3, 0, 0, 2, 0), 66532502474362970),
  ((3, 0, 1, 0, 1), 251039136195257600),
  ((3, 0, 1, 1, 0), 280541397312034740),
  ((3, 0, 2, 0, 0), 155021829214405940),
  ((3, 1, 0, 0, 1), 413705528558566400),
  ((3, 1, 0, 1, 0), 428017789675343540),
  ((3, 1, 1, 0, 0), 442330050792120680),
  ((3, 2, 0, 0, 0), 228321155954448910),
  ((4, 0, 0, 0, 1), 144092980230468800),
  ((4, 0, 0, 1, 0), 143873545509663085),
  ((4, 0, 1, 0, 0), 143654110788857370),
  ((4, 1, 0, 0, 0), 143434676068051655),
  ((5, 0, 0, 0, 0), 28643048269449188)
]


private theorem polynomial0_degree : ∀ t ∈ polynomial0, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial1 : Polynomial := [
  ((0, 0, 0, 0, 5), 113990989862237988),
  ((0, 0, 0, 1, 4), 756704506038703770),
  ((0, 0, 0, 2, 3), 2695288977163224680),
  ((0, 0, 0, 3, 2), 6304284362869374160),
  ((0, 0, 0, 4, 1), 8090429639910858960),
  ((0, 0, 0, 5, 0), 4036366146155593504),
  ((0, 0, 1, 0, 4), 569954949311189940),
  ((0, 0, 1, 1, 3), 2852414875785604560),
  ((0, 0, 1, 2, 2), 9140542926382042480),
  ((0, 0, 1, 3, 1), 17373643702267435840),
  ((0, 0, 1, 4, 0), 11663004033177967520),
  ((0, 0, 2, 0, 3), 965506750253169360),
  ((0, 0, 2, 1, 2), 5031040972985588080),
  ((0, 0, 2, 2, 1), 18048968075012993760),
  ((0, 0, 2, 3, 0), 19583111084179935040),
  ((0, 0, 3, 0, 2), 616700453514748320),
  ((0, 0, 3, 1, 1), 6574952884405496640),
  ((0, 0, 3, 2, 0), 13683590227430495040),
  ((0, 0, 4, 0, 1), 1068394275021717920),
  ((0, 0, 4, 1, 0), 5576340972621717920),
  ((0, 0, 5, 0, 0), 961236612311187008),
  ((0, 1, 0, 0, 4), 383205392583676110),
  ((0, 1, 0, 1, 3), 314251797244759760),
  ((0, 1, 0, 2, 2), -631767235844037520),
  ((0, 1, 0, 3, 1), 2385568844891435840),
  ((0, 1, 0, 4, 0), 3144177335577967520),
  ((0, 1, 1, 0, 3), 1358418421965493920),
  ((0, 1, 1, 1, 2), -103663498480983840),
  ((0, 1, 1, 2, 1), 5141130457897987520),
  ((0, 1, 1, 3, 0), 11794763057959870080),
  ((0, 1, 2, 0, 2), -284419361681835040),
  ((0, 1, 2, 1, 1), -1763856158911510080),
  ((0, 1, 2, 2, 0), 7123086016691485120),
  ((0, 1, 3, 0, 1), -1067974877289128320),
  ((0, 1, 3, 1, 0), 2740654220086871680),
  ((0, 1, 4, 0, 0), 298236363955935040),
  ((0, 2, 0, 0, 3), 1201292523343114040),
  ((0, 2, 0, 1, 2), 528103737363053680),
  ((0, 2, 0, 2, 1), 1562777190560833760),
  ((0, 2, 0, 3, 0), 5506408386803935040),
  ((0, 2, 1, 0, 2), 1502782684921710560),
  ((0, 2, 1, 1, 1), 1149330644312169920),
  ((0, 2, 1, 2, 0), 10153403070163485120),
  ((0, 2, 2, 0, 1), 1106505645678147520),
  ((0, 2, 2, 1, 0), 9694895823602307520),
  ((0, 2, 3, 0, 0), 2811734465735870080),
  ((0, 3, 0, 0, 2), 825820544160122480),
  ((0, 3, 0, 1, 1), -275631030832442560),
  ((0, 3, 0, 2, 0), 1262526993305055040),
  ((0, 3, 1, 0, 1), 105174304848932480),
  ((0, 3, 1, 1, 0), 2822021422235991680),
  ((0, 3, 2, 0, 0), 1021781608986430080),
  ((0, 4, 0, 0, 1), 121494910132576880),
  ((0, 4, 0, 1, 0), 779747214465468320),
  ((0, 4, 1, 0, 0), 465141303399685440),
  ((0, 5, 0, 0, 0), 30107078466780512),
  ((1, 0, 0, 0, 4), 196455835856162280),
  ((1, 0, 0, 1, 3), -2223911281296085040),
  ((1, 0, 0, 2, 2), -10404077398070117520),
  ((1, 0, 0, 3, 1), -12602506012484564160),
  ((1, 0, 0, 4, 0), -5374649362022032480),
  ((1, 0, 1, 0, 3), 785823343424649120),
  ((1, 0, 1, 1, 2), -10269408942933143840),
  ((1, 0, 1, 2, 1), -25815675234230012480),
  ((1, 0, 1, 3, 0), -15576696052440129920),
  ((1, 0, 2, 0, 2), -2418940083907915040),
  ((1, 0, 2, 1, 1), -23252570971039510080),
  ((1, 0, 2, 2, 0), -26804598648908514880),
  ((1, 0, 3, 0, 1), -6409526854665128320),
  ((1, 0, 3, 1, 0), -16824055450313128320),
  ((1, 0, 4, 0, 0), -4209710333644064960),
  ((1, 1, 0, 0, 3), 3795557968145383280),
  ((1, 1, 0, 1, 2), 269336910273947360),
  ((1, 1, 0, 2, 1), -13823832431006332480),
  ((1, 1, 0, 3, 0), -9654794656792129920),
  ((1, 1, 1, 0, 2), 7788998805391261120),
  ((1, 1, 1, 1, 1), -13852026575631660160),
  ((1, 1, 1, 2, 0), -28408451830873029760),
  ((1, 1, 2, 0, 1), -813889760771704960),
  ((1, 1, 2, 1, 0), -20884068563995384960),
  ((1, 1, 3, 0, 0), -6424312738928259840),
  ((1, 2, 0, 0, 2), 7654330350254287440),
  ((1, 2, 0, 1, 1), -28194144625327680),
  ((1, 2, 0, 2, 0), -13926259845684834880),
  ((1, 2, 1, 0, 1), 5925480742418797440),
  ((1, 2, 1, 1, 0), -18988473064492024960),
  ((1, 2, 2, 0, 0), -8741576958640709760),
  ((1, 3, 0, 0, 1), 3959718543154307520),
  ((1, 3, 0, 1, 0), -3374808812538126720),
  ((1, 3, 1, 0, 0), -3390131016801258240),
  ((1, 4, 0, 0, 0), -851363305266097440),
  ((2, 0, 0, 0, 3), 3402646296433058720),
  ((2, 0, 0, 1, 2), 5404041381740519280),
  ((2, 0, 0, 2, 1), -915994813891326240),
  ((2, 0, 0, 3, 0), -1866446630572064960),
  ((2, 0, 1, 0, 2), 10207938889299176160),
  ((2, 0, 1, 1, 1), 9400544395407849920),
  ((2, 0, 1, 2, 0), -1603853181964514880),
  ((2, 0, 2, 0, 1), 8800400521225987520),
  ((2, 0, 2, 1, 0), 4352014611474307520),
  ((2, 0, 3, 0, 0), 1995107928359870080),
  ((2, 1, 0, 0, 2), 15011836396857833040),
  ((2, 1, 0, 1, 1), 20633078418598352320),
  ((2, 1, 0, 2, 0), 2391633527787165120),
  ((2, 1, 1, 0, 1), 28616134425642477440),
  ((2, 1, 1, 1, 0), 17818001682451975040),
  ((2, 1, 2, 0, 0), 10433709694831290240),
  ((2, 2, 0, 0, 1), 18299595216343301280),
  ((2, 2, 0, 1, 0), 15426368154664809920),
  ((2, 2, 1, 0, 0), 16172376848270112640),
  ((2, 3, 0, 0, 0), 5639461847291805120),
  ((3, 0, 0, 0, 2), 6605244634805496640),
  ((3, 0, 0, 1, 1), 10621870813929618240),
  ((3, 0, 0, 2, 0), 2129040079179615040),
  ((3, 0, 1, 0, 1), 13210489269610993280),
  ((3, 0, 1, 1, 0), 8977324713985111680),
  ((3, 0, 2, 0, 0), 4960698534860990080),
  ((3, 1, 0, 0, 1), 15799107725292368320),
  ((3, 1, 0, 1, 0), 13696569269610993280),
  ((3, 1, 1, 0, 0), 14154561625347861760),
  ((3, 2, 0, 0, 0), 7306276990542365120),
  ((4, 0, 0, 0, 1), 4596931545243435840),
  ((4, 0, 0, 1, 0), 4603953456309218720),
  ((4, 0, 1, 0, 0), 4596931545243435840),
  ((4, 1, 0, 0, 0), 4589909634177652960),
  ((5, 0, 0, 0, 0), 916577544622374016)
]


private theorem polynomial1_degree : ∀ t ∈ polynomial1, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial2 : Polynomial := [
  ((0, 0, 0, 0, 5), 3647711675591615616),
  ((0, 0, 0, 1, 4), 15250565470317856800),
  ((0, 0, 0, 2, 3), 30992191938401586880),
  ((0, 0, 0, 3, 2), 31637971925381090240),
  ((0, 0, 0, 4, 1), 19581462345416045280),
  ((0, 0, 0, 5, 0), 4444841233672703840),
  ((0, 0, 1, 0, 4), 18238558377958078080),
  ((0, 0, 1, 1, 3), 58211811507364058880),
  ((0, 0, 1, 2, 2), 72632582981984598400),
  ((0, 0, 1, 3, 1), 56676008532225066240),
  ((0, 0, 1, 4, 0), 16113422116003740480),
  ((0, 0, 2, 0, 3), 30896216008101419520),
  ((0, 0, 2, 1, 2), 41793614225242768640),
  ((0, 0, 2, 2, 1), 28774381001595769600),
  ((0, 0, 2, 3, 0), 8364902326426871040),
  ((0, 0, 3, 0, 2), 19734414512471946240),
  ((0, 0, 3, 1, 1), 2646816475845893120),
  ((0, 0, 3, 2, 0), -9162858356182105600),
  ((0, 0, 4, 0, 1), 34188616800694973440),
  ((0, 0, 4, 1, 0), 21866090223642447360),
  ((0, 0, 5, 0, 0), 30759571593957984256),
  ((0, 1, 0, 0, 4), 12262572562677635520),
  ((0, 1, 0, 1, 3), 65756956246242288640),
  ((0, 1, 0, 2, 2), 117195248570301943040),
  ((0, 1, 0, 3, 1), 99975690231103296000),
  ((0, 1, 0, 4, 0), 28334990220723297920),
  ((0, 1, 1, 0, 3), 43469389502895805440),
  ((0, 1, 1, 1, 2), 122965364910564436480),
  ((0, 1, 1, 2, 1), 159241906463270438400),
  ((0, 1, 1, 3, 0), 61435498139546708480),
  ((0, 1, 2, 0, 2), -9101419573818721280),
  ((0, 1, 2, 1, 1), -41243934714931440640),
  ((0, 1, 2, 2, 0), -26618182819780876800),
  ((0, 1, 3, 0, 1), -34175196073252106240),
  ((0, 1, 3, 1, 0), -58938536301462210560),
  ((0, 1, 4, 0, 0), 9543563646589921280),
  ((0, 2, 0, 0, 3), 38441360746979649280),
  ((0, 2, 0, 1, 2), 130918945401877457920),
  ((0, 2, 0, 2, 1), 158673426098230458880),
  ((0, 2, 0, 3, 0), 57251174745305100800),
  ((0, 2, 1, 0, 2), 48089045917494737920),
  ((0, 2, 1, 1, 1), 113196982187695477760),
  ((0, 2, 1, 2, 0), 58698454831532582400),
  ((0, 2, 2, 0, 1), 35408180661700720640),
  ((0, 2, 2, 1, 0), 15253101839385564160),
  ((0, 2, 3, 0, 0), 89975502903547842560),
  ((0, 3, 0, 0, 2), 26426257413123919360),
  ((0, 3, 0, 1, 1), 58945400197149839360),
  ((0, 3, 0, 2, 0), 28217440224469867520),
  ((0, 3, 1, 0, 1), 3365577755165839360),
  ((0, 3, 1, 1, 0), -9089753513044264960),
  ((0, 3, 2, 0, 0), 32697011487565762560),
  ((0, 4, 0, 0, 1), 3887837124242460160),
  ((0, 4, 0, 1, 0), -1145857452810065920),
  ((0, 4, 1, 0, 0), 14884521708789934080),
  ((0, 5, 0, 0, 0), 963426510936976384),
  ((1, 0, 0, 0, 4), 6286586747397192960),
  ((1, 0, 0, 1, 3), 73302100985120518400),
  ((1, 0, 0, 2, 2), 161757914158619287680),
  ((1, 0, 0, 3, 1), 143275371929981525760),
  ((1, 0, 0, 4, 0), 40556558325442855360),
  ((1, 0, 1, 0, 3), 25146346989588771840),
  ((1, 0, 1, 1, 2), 162343501370643335680),
  ((1, 0, 1, 2, 1), 260935050923349337600),
  ((1, 0, 1, 3, 0), 106141191626239674880),
  ((1, 0, 2, 0, 2), -77406082685053281280),
  ((1, 0, 2, 1, 1), -90428318857400560640),
  ((1, 0, 2, 2, 0), -25747790571015436800),
  ((1, 0, 3, 0, 1), -205104859349284106240),
  ((1, 0, 3, 1, 0), -205341433497494210560),
  ((1, 0, 4, 0, 0), -134710730676610078720),
  ((1, 1, 0, 0, 3), 121457854980652264960),
  ((1, 1, 0, 1, 2), 484688155263833815040),
  ((1, 1, 0, 2, 1), 598717180656539816960),
  ((1, 1, 0, 3, 0), 218311274977303168000),
  ((1, 1, 1, 0, 2), 249247961772520355840),
  ((1, 1, 1, 1, 1), 694083876410452715520),
  ((1, 1, 1, 2, 0), 397529891280596044800),
  ((1, 1, 2, 0, 1), -26044472344694558720),
  ((1, 1, 2, 1, 0), -266386789324871680),
  ((1, 1, 3, 0, 0), -205578007645704314880),
  ((1, 2, 0, 0, 2), 244938571208137198080),
  ((1, 2, 0, 1, 1), 585135940608980398080),
  ((1, 2, 0, 2, 0), 310762459482175042560),
  ((1, 2, 1, 0, 1), 189615383757401518080),
  ((1, 2, 1, 1, 0), 213700490112771205120),
  ((1, 2, 2, 0, 0), -279730462676502712320),
  ((1, 3, 0, 0, 1), 126710993380937840640),
  ((1, 3, 0, 1, 0), 126465838112727736320),
  ((1, 3, 1, 0, 0), -108484192537640263680),
  ((1, 4, 0, 0, 0), -27243625768515118080),
  ((2, 0, 0, 0, 3), 108884681485857879040),
  ((2, 0, 0, 1, 2), 403516404578512147200),
  ((2, 0, 0, 2, 1), 468249655194865148160),
  ((2, 0, 0, 3, 0), 165240679164183330560),
  ((2, 0, 1, 0, 2), 326654044457573637120),
  ((2, 0, 1, 1, 1), 784512195267853276160),
  ((2, 0, 1, 2, 0), 423277681851611481600),
  ((2, 0, 2, 0, 1), 281612816679231600640),
  ((2, 0, 2, 1, 0), 307745763456916444160),
  ((2, 0, 3, 0, 0), 63843453707515842560),
  ((2, 1, 0, 0, 2), 480378764699450657280),
  ((2, 1, 0, 1, 1), 1088486425511607316480),
  ((2, 1, 0, 2, 0), 568166393133488501760),
  ((2, 1, 1, 0, 1), 915716301620559278080),
  ((2, 1, 1, 1, 0), 964506984935928965120),
  ((2, 1, 2, 0, 0), 333878710234601287680),
  ((2, 2, 0, 0, 1), 585587046922985640960),
  ((2, 2, 0, 1, 0), 597523186020670484480),
  ((2, 2, 1, 0, 0), 517516059144643604480),
  ((2, 3, 0, 0, 0), 180462779113337763840),
  ((3, 0, 0, 0, 2), 211367828313775892480),
  ((3, 0, 0, 1, 1), 464153551918453785600),
  ((3, 0, 0, 2, 0), 237685034805121840640),
  ((3, 0, 1, 0, 1), 422735656627551784960),
  ((3, 0, 1, 1, 0), 437840814319341680640),
  ((3, 0, 2, 0, 0), 158742353115551682560),
  ((3, 1, 0, 0, 1), 505571447209355786240),
  ((3, 1, 0, 1, 0), 512899324901145681920),
  ((3, 1, 1, 0, 0), 452945972011131576320),
  ((3, 2, 0, 0, 0), 233800863697355683840),
  ((4, 0, 0, 0, 1), 147101809447789946880),
  ((4, 0, 0, 1, 0), 146989458870737420800),
  ((4, 0, 1, 0, 0), 147101809447789946880),
  ((4, 1, 0, 0, 0), 146877108293684894720),
  ((5, 0, 0, 0, 0), 29330481427915968512)
]


private theorem polynomial2_degree : ∀ t ∈ polynomial2, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial3 : Polynomial := [
  ((0, 0, 0, 0, 5), 116726773618931699712),
  ((0, 0, 0, 1, 4), 488018095050171417600),
  ((0, 0, 0, 2, 3), 991750142028850780160),
  ((0, 0, 0, 3, 2), 1012415101612194887680),
  ((0, 0, 0, 4, 1), 626606795053313448960),
  ((0, 0, 0, 5, 0), 142234919477526522880),
  ((0, 0, 1, 0, 4), 583633868094658498560),
  ((0, 0, 1, 1, 3), 1862777968235649884160),
  ((0, 0, 1, 2, 2), 2324242655423507148800),
  ((0, 0, 1, 3, 1), 1813632273031202119680),
  ((0, 0, 1, 4, 0), 515629507712119695360),
  ((0, 0, 2, 0, 3), 988678912259245424640),
  ((0, 0, 2, 1, 2), 1337395655207768596480),
  ((0, 0, 2, 2, 1), 920780192051064627200),
  ((0, 0, 2, 3, 0), 267676874445659873280),
  ((0, 0, 3, 0, 2), 631501264399102279680),
  ((0, 0, 3, 1, 1), 84698127227068579840),
  ((0, 0, 3, 2, 0), -293211467397827379200),
  ((0, 0, 4, 0, 1), 1094035737622239150080),
  ((0, 0, 4, 1, 0), 699714887156558315520),
  ((0, 0, 5, 0, 0), 984306291006655496192),
  ((0, 1, 0, 0, 4), 296786548961197255680),
  ((0, 1, 0, 1, 3), 2224944915701804912640),
  ((0, 1, 0, 2, 2), 4463250603662739691520),
  ((0, 1, 0, 3, 1), 3892016994577357148160),
  ((0, 1, 0, 4, 0), 1102264776738658452480),
  ((0, 1, 1, 0, 3), 1097851783879753236480),
  ((0, 1, 1, 1, 2), 4564941860499324354560),
  ((0, 1, 1, 2, 1), 6722831318185916416000),
  ((0, 1, 1, 3, 0), 2681227036252582133760),
  ((0, 1, 2, 0, 2), -1384120036141952040960),
  ((0, 1, 2, 1, 1), -2106756057157312020480),
  ((0, 1, 2, 2, 0), -837855574252741017600),
  ((0, 1, 3, 0, 1), -3828480886760579399680),
  ((0, 1, 3, 1, 0), -4228479516783302737920),
  ((0, 1, 4, 0, 0), -2002674672480322519040),
  ((0, 2, 0, 0, 3), 2150271177707918346240),
  ((0, 2, 0, 1, 2), 8152988041953787361280),
  ((0, 2, 0, 2, 1), 9805122095597083392000),
  ((0, 2, 0, 3, 0), 3526425031094332794880),
  ((0, 2, 1, 0, 2), 4991928417180709847040),
  ((0, 2, 1, 1, 1), 12734344430928011755520),
  ((0, 2, 1, 2, 0), 7036048223709920870400),
  ((0, 2, 2, 0, 1), 2327812199969902100480),
  ((0, 2, 2, 1, 0), 2581859828055817093120),
  ((0, 2, 3, 0, 0), -414072408277125038080),
  ((0, 3, 0, 0, 2), 3852445686537950668800),
  ((0, 3, 0, 1, 1), 8786885272944765358080),
  ((0, 3, 0, 2, 0), 4579325310581021009920),
  ((0, 3, 1, 0, 1), 6125731679042713681920),
  ((0, 3, 1, 1, 0), 6427834143419990343680),
  ((0, 3, 2, 0, 0), 982350448644864081920),
  ((0, 4, 0, 0, 1), 2737718268170623349760),
  ((0, 4, 0, 1, 0), 2765463900904942515200),
  ((0, 4, 1, 0, 0), 2047928339549429596160),
  ((0, 5, 0, 0, 0), 564191033274716169216),
  ((1, 0, 0, 0, 4), 201170775916710174720),
  ((1, 0, 0, 1, 3), 2345667231523856588800),
  ((1, 0, 0, 2, 2), 5176253253075817205760),
  ((1, 0, 0, 3, 1), 4584811901759408824320),
  ((1, 0, 0, 4, 0), 1297809866414171371520),
  ((1, 0, 1, 0, 3), 804683103666840698880),
  ((1, 0, 1, 1, 2), 5194992043860586741760),
  ((1, 0, 1, 2, 1), 8349921629547178803200),
  ((1, 0, 1, 3, 0), 3396518132039669596160),
  ((1, 0, 2, 0, 2), -2476994645921705000960),
  ((1, 0, 2, 1, 1), -2893706203436817940480),
  ((1, 0, 2, 2, 0), -823929298272493977600),
  ((1, 0, 3, 0, 1), -6563355499177091399680),
  ((1, 0, 3, 1, 0), -6570925871919814737920),
  ((1, 0, 4, 0, 0), -4310743381651522519040),
  ((1, 1, 0, 0, 3), 5427635487237888368640),
  ((1, 1, 0, 1, 2), 20667535430733729751040),
  ((1, 1, 0, 2, 1), 24563463856740321812480),
  ((1, 1, 0, 3, 0), 8780682132890717265920),
  ((1, 1, 1, 0, 2), 14440896811002682081280),
  ((1, 1, 1, 1, 1), 36209732271138548285440),
  ((1, 1, 1, 2, 0), 19905364079741104128000),
  ((1, 1, 2, 0, 1), 8594898576220298280960),
  ((1, 1, 2, 1, 0), 9843602241992128266240),
  ((1, 1, 3, 0, 0), -1246257603690762076160),
  ((1, 2, 0, 0, 2), 14718396684386929520640),
  ((1, 2, 0, 1, 1), 33236555579100451102720),
  ((1, 2, 0, 2, 0), 17281202801316140544000),
  ((1, 2, 1, 0, 1), 26314039655049403432960),
  ((1, 2, 1, 1, 0), 27649895223541233418240),
  ((1, 2, 2, 0, 0), 6914032137114839285760),
  ((1, 3, 0, 0, 1), 13612026666584545075200),
  ((1, 3, 0, 1, 0), 13792672081361821736960),
  ((1, 3, 1, 0, 0), 11495172318304805847040),
  ((1, 4, 0, 0, 0), 3538490727729093765120),
  ((2, 0, 0, 0, 3), 3484309807547452129280),
  ((2, 0, 0, 1, 2), 12912524946512388710400),
  ((2, 0, 0, 2, 1), 14983988966235684741120),
  ((2, 0, 0, 3, 0), 5287701733253866577920),
  ((2, 0, 1, 0, 2), 10452929422642356387840),
  ((2, 0, 1, 1, 1), 25104390248571304837120),
  ((2, 0, 1, 2, 0), 13544885819251567411200),
  ((2, 0, 2, 0, 1), 9011610133735411220480),
  ((2, 0, 2, 1, 0), 9847864430621326213120),
  ((2, 0, 3, 0, 0), 2042990518640506961920),
  ((2, 1, 0, 0, 2), 17831715994252453355520),
  ((2, 1, 0, 1, 1), 39695153300271498772480),
  ((2, 1, 0, 2, 0), 20499543960781664378880),
  ((2, 1, 1, 0, 1), 34942772344051434127360),
  ((2, 1, 1, 1, 0), 36448470846303264112640),
  ((2, 1, 2, 0, 0), 12961692313300101365760),
  ((2, 2, 0, 0, 1), 23879297961902341447680),
  ((2, 2, 0, 1, 0), 24145263311588256440320),
  ((2, 2, 1, 0, 0), 22071718654918224117760),
  ((2, 3, 0, 0, 0), 8225731336986695475200),
  ((3, 0, 0, 0, 2), 6763770506040828559360),
  ((3, 0, 0, 1, 1), 14852913661390521139200),
  ((3, 0, 0, 2, 0), 7605921113763898900480),
  ((3, 0, 1, 0, 1), 13527541012081657118720),
  ((3, 0, 1, 1, 0), 14010906058218933780480),
  ((3, 0, 2, 0, 0), 5079755299697653841920),
  ((3, 1, 0, 0, 1), 17503658960008249180160),
  ((3, 1, 0, 1, 0), 17613714566145525841920),
  ((3, 1, 1, 0, 0), 16661651356836661821440),
  ((3, 2, 0, 0, 0), 8916912889210039582720),
  ((4, 0, 0, 0, 1), 4707257902329278300160),
  ((4, 0, 0, 1, 0), 4703662683863597465600),
  ((4, 0, 1, 0, 0), 4707257902329278300160),
  ((4, 1, 0, 0, 0), 4696472246932235796480),
  ((5, 0, 0, 0, 0), 938575405693310992384)
]


private theorem polynomial3_degree : ∀ t ∈ polynomial3, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial4 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 15616579041605485363200),
  ((0, 0, 0, 2, 3), 31736004544923224965120),
  ((0, 0, 0, 3, 2), 32397283251590236405760),
  ((0, 0, 0, 4, 1), 20051417441706030366720),
  ((0, 0, 0, 5, 0), 4551517423280848732160),
  ((0, 0, 1, 0, 4), 12556874304181898772480),
  ((0, 0, 1, 1, 3), 67335123196152103567360),
  ((0, 0, 1, 2, 2), 120007934535989189672960),
  ((0, 0, 1, 3, 1), 102375106796649775104000),
  ((0, 0, 1, 4, 0), 29015029986020657070080),
  ((0, 0, 2, 0, 3), 42221374587788306022400),
  ((0, 0, 2, 1, 2), 155559301164645952389120),
  ((0, 0, 2, 2, 1), 194037526302671425372160),
  ((0, 0, 2, 3, 0), 71615173917913568378880),
  ((0, 0, 3, 0, 2), 61484826188642328903680),
  ((0, 0, 3, 1, 1), 148593183335008306462720),
  ((0, 0, 3, 2, 0), 80134664669380579819520),
  ((0, 0, 4, 0, 1), 43554178573182988779520),
  ((0, 0, 4, 1, 0), 45382444375881202073600),
  ((0, 0, 5, 0, 0), 9442142035715883073536),
  ((0, 1, 0, 0, 4), 9497169566758312181760),
  ((0, 1, 0, 1, 3), 71198237302457757204480),
  ((0, 1, 0, 2, 2), 142824019317207670128640),
  ((0, 1, 0, 3, 1), 124544543826475428741120),
  ((0, 1, 0, 4, 0), 35272472855637070479360),
  ((0, 1, 1, 0, 3), 104407796337882265681920),
  ((0, 1, 1, 1, 2), 403719636659728865689600),
  ((0, 1, 1, 2, 1), 500580722798819811655680),
  ((0, 1, 1, 3, 0), 183390546706292790394880),
  ((0, 1, 2, 0, 2), 247107942152905467166720),
  ((0, 1, 2, 1, 1), 590385036114021880299520),
  ((0, 1, 2, 2, 0), 316536419730160219914240),
  ((0, 1, 3, 0, 1), 228851395974077608755200),
  ((0, 1, 3, 1, 0), 238709232550630461931520),
  ((0, 1, 4, 0, 0), 62141767281795828776960),
  ((0, 2, 0, 0, 3), 68808677686653387079680),
  ((0, 2, 0, 1, 2), 260895617342521195560960),
  ((0, 2, 0, 2, 1), 313763907059106668544000),
  ((0, 2, 0, 3, 0), 112845600995018649436160),
  ((0, 2, 1, 0, 2), 315365201625082229882880),
  ((0, 2, 1, 1, 1), 735534400160455405731840),
  ((0, 2, 1, 2, 0), 389076016400416982630400),
  ((0, 2, 2, 0, 1), 420169198535373175848960),
  ((0, 2, 2, 1, 0), 435016146905482455613440),
  ((0, 2, 3, 0, 0), 149954365091863911792640),
  ((0, 3, 0, 0, 2), 123278261969214421401600),
  ((0, 3, 0, 1, 1), 281180328734232491458560),
  ((0, 3, 0, 2, 0), 146538409938592672317440),
  ((0, 3, 1, 0, 1), 315804133530036140113920),
  ((0, 3, 1, 1, 0), 323528099596508993290240),
  ((0, 3, 2, 0, 0), 165626032831490923233280),
  ((0, 4, 0, 0, 1), 87606984581459947192320),
  ((0, 4, 0, 1, 0), 88494844828958160486400),
  ((0, 4, 1, 0, 0), 89382705076456373780480),
  ((0, 5, 0, 0, 0), 18054113064790917414912),
  ((1, 0, 0, 0, 4), 6437464829334725591040),
  ((1, 0, 0, 1, 3), 75061351408763410841600),
  ((1, 0, 0, 2, 2), 165640104098426150584320),
  ((1, 0, 0, 3, 1), 146713980856301082378240),
  ((1, 0, 0, 4, 0), 41529915725253483888640),
  ((1, 0, 1, 0, 3), 124372843500187919319040),
  ((1, 0, 1, 1, 2), 496320670990165826600960),
  ((1, 0, 1, 2, 1), 613086392992296772567040),
  ((1, 0, 1, 3, 0), 223550745576758444032000),
  ((1, 0, 2, 0, 2), 309761405739883947622400),
  ((1, 0, 2, 1, 1), 734990522223018841210880),
  ((1, 0, 2, 2, 0), 392668845452178700369920),
  ((1, 0, 3, 0, 1), 283486077655423262392320),
  ((1, 0, 3, 1, 0), 295888687597736115568640),
  ((1, 0, 4, 0, 0), 77072824385012242186240),
  ((1, 1, 0, 0, 3), 173684335591612427796480),
  ((1, 1, 0, 1, 2), 661361133783479352033280),
  ((1, 1, 0, 2, 1), 786030843415690297999360),
  ((1, 1, 0, 3, 0), 280981828252502952509440),
  ((1, 1, 1, 0, 2), 801669260792121420677120),
  ((1, 1, 1, 1, 1), 1849600621946904733286400),
  ((1, 1, 1, 2, 0), 974471232020870926172160),
  ((1, 1, 2, 0, 1), 1047931361154783312609280),
  ((1, 1, 2, 1, 0), 1084653501064281872138240),
  ((1, 1, 3, 0, 0), 373791880324593477222400),
  ((1, 2, 0, 0, 2), 470988693900381744660480),
  ((1, 2, 0, 1, 1), 1063569778531214435287040),
  ((1, 2, 0, 2, 0), 552998489642116497408000),
  ((1, 2, 1, 0, 1), 1185162169261665381253120),
  ((1, 2, 1, 1, 0), 1215046749547483940782080),
  ((1, 2, 2, 0, 0), 622465664916651250155520),
  ((1, 3, 0, 0, 1), 435584853330705442406400),
  ((1, 3, 0, 1, 0), 441365506603578295582720),
  ((1, 3, 1, 0, 0), 447146159876451148759040),
  ((1, 4, 0, 0, 0), 113231703287331000483840),
  ((2, 0, 0, 0, 3), 111497913841518468136960),
  ((2, 0, 0, 1, 2), 413200798288396438732800),
  ((2, 0, 0, 2, 1), 479487646919541911715840),
  ((2, 0, 0, 3, 0), 169206455464123730493440),
  ((2, 0, 1, 0, 2), 491907855052237473054720),
  ((2, 0, 1, 1, 1), 1114610099723885892075520),
  ((2, 0, 1, 2, 0), 581802386568692225802240),
  ((2, 0, 2, 0, 1), 622702244671648419020800),
  ((2, 0, 2, 1, 0), 640820469667677698785280),
  ((2, 0, 3, 0, 0), 219646231554568992849920),
  ((2, 1, 0, 0, 2), 570614911816078507376640),
  ((2, 1, 0, 1, 1), 1270244905608687960719360),
  ((2, 1, 0, 2, 0), 655985406745013260124160),
  ((2, 1, 1, 0, 1), 1399259987585218906685440),
  ((2, 1, 1, 1, 0), 1428633832715837466214400),
  ((2, 1, 2, 0, 0), 729003838923228012871680),
  ((2, 2, 0, 0, 1), 764137534780874926325760),
  ((2, 2, 0, 1, 0), 772648425970824206090240),
  ((2, 2, 1, 0, 0), 781159317160773485854720),
  ((2, 3, 0, 0, 0), 263223402783574255206400),
  ((3, 0, 0, 0, 2), 216440656193306513899520),
  ((3, 0, 0, 1, 1), 475293237164496676454400),
  ((3, 0, 0, 2, 0), 243389475640444764815360),
  ((3, 0, 1, 0, 1), 517705161942380325109760),
  ((3, 0, 1, 1, 0), 525208908698773178286080),
  ((3, 0, 2, 0, 0), 266356327727583015731200),
  ((3, 1, 0, 0, 1), 560117086720263973765120),
  ((3, 1, 0, 1, 0), 563638866116656826941440),
  ((3, 1, 1, 0, 0), 567160645513049680117760),
  ((3, 2, 0, 0, 0), 285341212454721266647040),
  ((4, 0, 0, 0, 1), 150632252874536905605120),
  ((4, 0, 0, 1, 0), 150517205883635118899200),
  ((4, 0, 1, 0, 0), 150402158892733332193280),
  ((4, 1, 0, 0, 0), 150287111901831545487360),
  ((5, 0, 0, 0, 0), 30034412982185951756288)
]


private theorem polynomial4_degree : ∀ t ∈ polynomial4, degree t.1 = 5 := by decide +kernel

private theorem polynomial4_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial4 x :=
  eval_nonnegative polynomial4 (by decide +kernel) x hx


private noncomputable def polynomial5 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 15616579041605485363200),
  ((0, 0, 0, 2, 3), 31736004544923224965120),
  ((0, 0, 0, 3, 2), 32397283251590236405760),
  ((0, 0, 0, 4, 1), 20051417441706030366720),
  ((0, 0, 0, 5, 0), 4551517423280848732160),
  ((0, 0, 1, 0, 4), 18676283779029071953920),
  ((0, 0, 1, 1, 3), 59608894983540796293120),
  ((0, 0, 1, 2, 2), 74375764973552228761600),
  ((0, 0, 1, 3, 1), 58036232736998467829760),
  ((0, 0, 1, 4, 0), 16500144246787830251520),
  ((0, 0, 2, 0, 3), 31637725192295853588480),
  ((0, 0, 2, 1, 2), 42796660966648595087360),
  ((0, 0, 2, 2, 1), 29464966145634068070400),
  ((0, 0, 2, 3, 0), 8565659982261115944960),
  ((0, 0, 3, 0, 2), 20208040460771272949760),
  ((0, 0, 3, 1, 1), 2710340071266194554880),
  ((0, 0, 3, 2, 0), -9382766956730476134400),
  ((0, 0, 4, 0, 1), 35009143603911652802560),
  ((0, 0, 4, 1, 0), 22390876389009866096640),
  ((0, 0, 5, 0, 0), 31497801312212975878144),
  ((0, 1, 0, 0, 4), 9497169566758312181760),
  ((0, 1, 0, 1, 3), 71198237302457757204480),
  ((0, 1, 0, 2, 2), 142824019317207670128640),
  ((0, 1, 0, 3, 1), 124544543826475428741120),
  ((0, 1, 0, 4, 0), 35272472855637070479360),
  ((0, 1, 1, 0, 3), 35131257084152103567360),
  ((0, 1, 1, 1, 2), 146078139535978379345920),
  ((0, 1, 1, 2, 1), 215130602181949325312000),
  ((0, 1, 1, 3, 0), 85799265160082628280320),
  ((0, 1, 2, 0, 2), -44291841156542465310720),
  ((0, 1, 2, 1, 1), -67416193829033984655360),
  ((0, 1, 2, 2, 0), -26811378376087712563200),
  ((0, 1, 3, 0, 1), -122511388376338540789760),
  ((0, 1, 3, 1, 0), -135311344537065687613440),
  ((0, 1, 4, 0, 0), -64085589519370320609280),
  ((0, 2, 0, 0, 3), 68808677686653387079680),
  ((0, 2, 0, 1, 2), 260895617342521195560960),
  ((0, 2, 0, 2, 1), 313763907059106668544000),
  ((0, 2, 0, 3, 0), 112845600995018649436160),
  ((0, 2, 1, 0, 2), 159741709349782715105280),
  ((0, 2, 1, 1, 1), 407499021789696376176640),
  ((0, 2, 1, 2, 0), 225153543158717467852800),
  ((0, 2, 2, 0, 1), 74489990399036867215360),
  ((0, 2, 2, 1, 0), 82619514497786146979840),
  ((0, 2, 3, 0, 0), -13250317064868001218560),
  ((0, 3, 0, 0, 2), 123278261969214421401600),
  ((0, 3, 0, 1, 1), 281180328734232491458560),
  ((0, 3, 0, 2, 0), 146538409938592672317440),
  ((0, 3, 1, 0, 1), 196023413729366837821440),
  ((0, 3, 1, 1, 0), 205690692589439690997760),
  ((0, 3, 2, 0, 0), 31435214356635650621440),
  ((0, 4, 0, 0, 1), 87606984581459947192320),
  ((0, 4, 0, 1, 0), 88494844828958160486400),
  ((0, 4, 1, 0, 0), 65533706865581747077120),
  ((0, 5, 0, 0, 0), 18054113064790917414912),
  ((1, 0, 0, 0, 4), 12556874304181898772480),
  ((1, 0, 0, 1, 3), 67335123196152103567360),
  ((1, 0, 0, 2, 2), 120007934535989189672960),
  ((1, 0, 0, 3, 1), 102375106796649775104000),
  ((1, 0, 0, 4, 0), 29015029986020657070080),
  ((1, 0, 1, 0, 3), 44512654850965304770560),
  ((1, 0, 1, 1, 2), 125916533668417982955520),
  ((1, 0, 1, 2, 1), 163063712218388928921600),
  ((1, 0, 1, 3, 0), 62909950094895829483520),
  ((1, 0, 2, 0, 2), -9319853643590370590720),
  ((1, 0, 2, 1, 1), -42233789148089795215360),
  ((1, 0, 2, 2, 0), -27257019207455617843200),
  ((1, 0, 3, 0, 1), -34995400779010156789760),
  ((1, 0, 3, 1, 0), -60353061172697303613440),
  ((1, 0, 4, 0, 0), 9772609174108079390720),
  ((1, 1, 0, 0, 3), 104407796337882265681920),
  ((1, 1, 0, 1, 2), 403719636659728865689600),
  ((1, 1, 0, 2, 1), 500580722798819811655680),
  ((1, 1, 0, 3, 0), 183390546706292790394880),
  ((1, 1, 1, 0, 2), 186762507819500447989760),
  ((1, 1, 1, 1, 1), 511939522509182787911680),
  ((1, 1, 1, 2, 0), 291674446899769953484800),
  ((1, 1, 2, 0, 1), -46248705344983038689280),
  ((1, 1, 2, 1, 0), -45469380933724479160320),
  ((1, 1, 3, 0, 0), -148111300697792834437120),
  ((1, 2, 0, 0, 2), 315365201625082229882880),
  ((1, 2, 0, 1, 1), 735534400160455405731840),
  ((1, 2, 0, 2, 0), 389076016400416982630400),
  ((1, 2, 1, 0, 1), 495514624879827322142720),
  ((1, 2, 1, 1, 0), 525017838074445881671680),
  ((1, 2, 2, 0, 0), 90749038596535426744320),
  ((1, 3, 0, 0, 1), 315804133530036140113920),
  ((1, 3, 0, 1, 0), 323528099596508993290240),
  ((1, 3, 1, 0, 0), 215357971449512544174080),
  ((1, 4, 0, 0, 0), 89382705076456373780480),
  ((2, 0, 0, 0, 3), 42221374587788306022400),
  ((2, 0, 0, 1, 2), 155559301164645952389120),
  ((2, 0, 0, 2, 1), 194037526302671425372160),
  ((2, 0, 0, 3, 0), 71615173917913568378880),
  ((2, 0, 1, 0, 2), 59147551391970025799680),
  ((2, 0, 1, 1, 1), 156568577787030997565440),
  ((2, 0, 1, 2, 0), 88139142564104778547200),
  ((2, 0, 2, 0, 1), -32913935504499424624640),
  ((2, 0, 2, 1, 0), -45332990897590144860160),
  ((2, 0, 3, 0, 0), -42855360783192225218560),
  ((2, 1, 0, 0, 2), 247107942152905467166720),
  ((2, 1, 0, 1, 1), 590385036114021880299520),
  ((2, 1, 0, 2, 0), 316536419730160219914240),
  ((2, 1, 1, 0, 1), 325177014689682339921920),
  ((2, 1, 1, 1, 0), 347601894239500899450880),
  ((2, 1, 2, 0, 0), -22345028261232959815680),
  ((2, 2, 0, 0, 1), 420169198535373175848960),
  ((2, 2, 0, 1, 0), 435016146905482455613440),
  ((2, 2, 1, 0, 0), 277260525634532220600320),
  ((2, 3, 0, 0, 0), 165626032831490923233280),
  ((3, 0, 0, 0, 2), 61484826188642328903680),
  ((3, 0, 0, 1, 1), 148593183335008306462720),
  ((3, 0, 0, 2, 0), 80134664669380579819520),
  ((3, 0, 1, 0, 1), 64947350930040647843840),
  ((3, 0, 1, 1, 0), 67170867409313501020160),
  ((3, 0, 2, 0, 0), -19250682096893621698560),
  ((3, 1, 0, 0, 1), 228851395974077608755200),
  ((3, 1, 0, 1, 0), 238709232550630461931520),
  ((3, 1, 1, 0, 0), 123342257929773152993280),
  ((3, 2, 0, 0, 0), 149954365091863911792640),
  ((4, 0, 0, 0, 1), 43554178573182988779520),
  ((4, 0, 0, 1, 0), 45382444375881202073600),
  ((4, 0, 1, 0, 0), 17348595972146588549120),
  ((4, 1, 0, 0, 0), 62141767281795828776960),
  ((5, 0, 0, 0, 0), 9442142035715883073536)
]


private theorem polynomial5_degree : ∀ t ∈ polynomial5, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial6 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 499730529331375531622400),
  ((0, 0, 0, 2, 3), 1015552145437543198883840),
  ((0, 0, 0, 3, 2), 1036713064050887564984320),
  ((0, 0, 0, 4, 1), 641645358134592971735040),
  ((0, 0, 0, 5, 0), 145648557544987159429120),
  ((0, 0, 1, 0, 4), 450775253532598146170880),
  ((0, 0, 1, 1, 3), 2092914116575976855961600),
  ((0, 0, 1, 2, 2), 3475196548652158382243840),
  ((0, 0, 1, 3, 1), 2921292425015582345134080),
  ((0, 0, 1, 4, 0), 828361873638798411694080),
  ((0, 0, 2, 0, 3), 1084621279704810753884160),
  ((0, 0, 2, 1, 2), 3598163342761185359953920),
  ((0, 0, 2, 2, 1), 4466875803093520495411200),
  ((0, 0, 2, 3, 0), 1657684209098899149291520),
  ((0, 0, 3, 0, 2), 1035744682492903776583680),
  ((0, 0, 3, 1, 1), 2495893987064644310138880),
  ((0, 0, 3, 2, 0), 1341991231057967805890560),
  ((0, 0, 4, 0, 1), 541236287874873528483840),
  ((0, 0, 4, 1, 0), 527769167536256353894400),
  ((0, 0, 5, 0, 0), 69184929014982969163776),
  ((0, 1, 0, 0, 4), 303909426136265989816320),
  ((0, 1, 0, 1, 3), 2278343593678648230543360),
  ((0, 1, 0, 2, 2), 4570368618150645444116480),
  ((0, 1, 0, 3, 1), 3985425402447213719715840),
  ((0, 1, 0, 4, 0), 1128719131380386255339520),
  ((0, 1, 1, 0, 3), 2763977799319342043627520),
  ((0, 1, 1, 1, 2), 10685909987536332327485440),
  ((0, 1, 1, 2, 1), 13482534660802602598400000),
  ((0, 1, 1, 3, 0), 4983847474401918834442240),
  ((0, 1, 2, 0, 2), 5160210907605329832837120),
  ((0, 1, 2, 1, 1), 12728982687624449936588800),
  ((0, 1, 2, 2, 0), 6904887502057001920757760),
  ((0, 1, 3, 0, 1), 3859867087742701983498240),
  ((0, 1, 3, 1, 0), 4003916566170633285140480),
  ((0, 1, 4, 0, 0), 712249624414164408401920),
  ((0, 2, 0, 0, 3), 2201877685972908386549760),
  ((0, 2, 0, 1, 2), 8348659754960678257950720),
  ((0, 2, 0, 2, 1), 10040445025891413393408000),
  ((0, 2, 0, 3, 0), 3611059231840596781957120),
  ((0, 2, 1, 0, 2), 8473223924118815668961280),
  ((0, 2, 1, 1, 1), 20016640127878301608837120),
  ((0, 2, 1, 2, 0), 10636300367591927756881920),
  ((0, 2, 2, 0, 1), 9505617112607176510668800),
  ((0, 2, 2, 1, 0), 9845285289918833463132160),
  ((0, 2, 3, 0, 0), 2619194791385754429030400),
  ((0, 3, 0, 0, 2), 3944904383014861484851200),
  ((0, 3, 0, 1, 1), 8997770519495439726673920),
  ((0, 3, 0, 2, 0), 4689229118034965514158080),
  ((0, 3, 1, 0, 1), 8743221632883306025451520),
  ((0, 3, 1, 1, 0), 8954721150484357327093760),
  ((0, 3, 2, 0, 0), 3792889379734974504632320),
  ((0, 4, 0, 0, 1), 2803423506606718310154240),
  ((0, 4, 0, 1, 0), 2831835034526661135564800),
  ((0, 4, 1, 0, 0), 2492868355032581346426880),
  ((0, 5, 0, 0, 0), 577731618073309357277184),
  ((1, 0, 0, 0, 4), 401819977733820760719360),
  ((1, 0, 0, 1, 3), 2154723942276867314155520),
  ((1, 0, 0, 2, 2), 3840253905151654069534720),
  ((1, 0, 0, 3, 1), 3276003417492792803328000),
  ((1, 0, 0, 4, 0), 928480959552661026242560),
  ((1, 0, 1, 0, 3), 2382727219021561127239680),
  ((1, 0, 1, 1, 2), 8474178725250349578321920),
  ((1, 0, 1, 2, 1), 10618310960275339849236480),
  ((1, 0, 1, 3, 0), 3940807948819017918054400),
  ((1, 0, 2, 0, 2), 3942462846407938458255360),
  ((1, 0, 2, 1, 1), 9641921068172387187425280),
  ((1, 0, 2, 2, 0), 5227947552741850546176000),
  ((1, 0, 3, 0, 1), 2920298609143481067110400),
  ((1, 0, 3, 1, 0), 2970893982258132368752640),
  ((1, 0, 4, 0, 0), 514302047197639179304960),
  ((1, 1, 0, 0, 3), 3341049482812232501821440),
  ((1, 1, 0, 1, 2), 12919028373111323702067200),
  ((1, 1, 0, 2, 1), 16018583129562233972981760),
  ((1, 1, 0, 3, 0), 5868497494601369292636160),
  ((1, 1, 1, 0, 2), 13079886577114638524088320),
  ((1, 1, 1, 1, 1), 31728133165281497590005760),
  ((1, 1, 1, 2, 0), 17117223675209662699929600),
  ((1, 1, 2, 0, 1), 15137543560038240207503360),
  ((1, 1, 2, 1, 0), 15801204752037554112430080),
  ((1, 1, 3, 0, 0), 4147966044598564586782720),
  ((1, 2, 0, 0, 2), 10091686452002631356252160),
  ((1, 2, 0, 1, 1), 23537100805134572983418880),
  ((1, 2, 0, 2, 0), 12450432524813343444172800),
  ((1, 2, 1, 0, 1), 23086832407518971879751680),
  ((1, 2, 1, 1, 0), 23929634189823565784678400),
  ((1, 2, 2, 0, 0), 10184953467230490415595520),
  ((1, 3, 0, 0, 1), 10105732272961156483645440),
  ((1, 3, 0, 1, 0), 10352899187088287785287680),
  ((1, 3, 1, 0, 0), 9166220668085408628736000),
  ((1, 4, 0, 0, 0), 2860246562446603960975360),
  ((2, 0, 0, 0, 3), 1351083986809225792716800),
  ((2, 0, 0, 1, 2), 4977897637268670476451840),
  ((2, 0, 0, 2, 1), 6209200841685485611909120),
  ((2, 0, 0, 3, 0), 2291685565373234188124160),
  ((2, 0, 1, 0, 2), 4900087896718007887462400),
  ((2, 0, 1, 1, 1), 11951257822416846045839360),
  ((2, 0, 1, 2, 0), 6474808996708239975383040),
  ((2, 0, 2, 0, 1), 5699458221764448729169920),
  ((2, 0, 2, 1, 0), 5898280401979145681633280),
  ((2, 0, 3, 0, 0), 1510744677686391835197440),
  ((2, 1, 0, 0, 2), 7907454148892974949335040),
  ((2, 1, 0, 1, 1), 18892321155648700169584640),
  ((2, 1, 0, 2, 0), 10129165431365127037255680),
  ((2, 1, 1, 0, 1), 18648246588166859065917440),
  ((2, 1, 1, 1, 0), 19482147008807452970844160),
  ((2, 1, 2, 0, 0), 8232432972018434008678400),
  ((2, 2, 0, 0, 1), 13445414353131941627166720),
  ((2, 2, 0, 1, 0), 13920516700975438579630080),
  ((2, 2, 1, 0, 0), 12386217986064079844802560),
  ((2, 3, 0, 0, 0), 5300033050607709543464960),
  ((3, 0, 0, 0, 2), 1967514438036554524917760),
  ((3, 0, 0, 1, 1), 4754981866720265806807040),
  ((3, 0, 0, 2, 0), 2564309269420178554224640),
  ((3, 0, 1, 0, 1), 4700779950465892105584640),
  ((3, 0, 1, 1, 0), 4894081599359103407226880),
  ((3, 0, 2, 0, 0), 2032367527397947544698880),
  ((3, 1, 0, 0, 1), 7323244671170483480166400),
  ((3, 1, 0, 1, 0), 7638695441620174781808640),
  ((3, 1, 1, 0, 0), 6772015809816015625256960),
  ((3, 2, 0, 0, 0), 4798539682939645177364480),
  ((4, 0, 0, 0, 1), 1393733714341855640944640),
  ((4, 0, 0, 1, 0), 1452238220028198466355200),
  ((4, 0, 1, 0, 0), 1271845812063078677217280),
  ((4, 1, 0, 0, 0), 1988536553017466520862720),
  ((5, 0, 0, 0, 0), 302148545142908258353152)
]


private theorem polynomial6_degree : ∀ t ∈ polynomial6, degree t.1 = 5 := by decide +kernel

private theorem polynomial6_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial6 x :=
  eval_nonnegative polynomial6 (by decide +kernel) x hx


private noncomputable def polynomial7 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 499730529331375531622400),
  ((0, 0, 0, 2, 3), 1015552145437543198883840),
  ((0, 0, 0, 3, 2), 1036713064050887564984320),
  ((0, 0, 0, 4, 1), 641645358134592971735040),
  ((0, 0, 0, 5, 0), 145648557544987159429120),
  ((0, 0, 1, 0, 4), 597641080928930302525440),
  ((0, 0, 1, 1, 3), 1907484639473305481379840),
  ((0, 0, 1, 2, 2), 2380024479153671320371200),
  ((0, 0, 1, 3, 1), 1857159447583950970552320),
  ((0, 0, 1, 4, 0), 528004615897210568048640),
  ((0, 0, 2, 0, 3), 1012407206153467314831360),
  ((0, 0, 2, 1, 2), 1369493150932755042795520),
  ((0, 0, 2, 2, 1), 942878916660290178252800),
  ((0, 0, 2, 3, 0), 274101119432355710238720),
  ((0, 0, 3, 0, 2), 646657294744680734392320),
  ((0, 0, 3, 1, 1), 86730882280518225756160),
  ((0, 0, 3, 2, 0), -300248542615375236300800),
  ((0, 0, 4, 0, 1), 1120292595325172889681920),
  ((0, 0, 4, 1, 0), 716508044448315715092480),
  ((0, 0, 5, 0, 0), 1007929641990815228100608),
  ((0, 1, 0, 0, 4), 450775253532598146170880),
  ((0, 1, 0, 1, 3), 2092914116575976855961600),
  ((0, 1, 0, 2, 2), 3475196548652158382243840),
  ((0, 1, 0, 3, 1), 2921292425015582345134080),
  ((0, 1, 0, 4, 0), 828361873638798411694080),
  ((0, 1, 1, 0, 3), 1574507319499900971909120),
  ((0, 1, 1, 1, 2), 3706743383508409112330240),
  ((0, 1, 1, 2, 1), 4384968551571479383244800),
  ((0, 1, 1, 3, 0), 1646889361993677762723840),
  ((0, 1, 2, 0, 2), 261316483612341656616960),
  ((0, 1, 2, 1, 1), -948562777843766415851520),
  ((0, 1, 2, 2, 0), -879354867940466255462400),
  ((0, 1, 3, 0, 1), 280402976628929126727680),
  ((0, 1, 3, 1, 0), -731965423696419571630080),
  ((0, 1, 4, 0, 0), 1494454672667112940503040),
  ((0, 2, 0, 0, 3), 1084621279704810753884160),
  ((0, 2, 0, 1, 2), 3598163342761185359953920),
  ((0, 2, 0, 2, 1), 4466875803093520495411200),
  ((0, 2, 0, 3, 0), 1657684209098899149291520),
  ((0, 2, 1, 0, 2), 1054257187352092826664960),
  ((0, 2, 1, 1, 1), 2246381234763415924244480),
  ((0, 2, 1, 2, 0), 1147059884290804914585600),
  ((0, 2, 2, 0, 1), -663914504852070706708480),
  ((0, 2, 2, 1, 0), -1511754086234813754245120),
  ((0, 2, 3, 0, 0), 363082703838243801006080),
  ((0, 3, 0, 0, 2), 1035744682492903776583680),
  ((0, 3, 0, 1, 1), 2495893987064644310138880),
  ((0, 3, 0, 2, 0), 1341991231057967805890560),
  ((0, 3, 1, 0, 1), 470023215256286244372480),
  ((0, 3, 1, 1, 0), 218236774119417546014720),
  ((0, 3, 2, 0, 0), -311405043328242071633920),
  ((0, 4, 0, 0, 1), 541236287874873528483840),
  ((0, 4, 0, 1, 0), 527769167536256353894400),
  ((0, 4, 1, 0, 0), -20400334264334716764160),
  ((0, 5, 0, 0, 0), 69184929014982969163776),
  ((1, 0, 0, 0, 4), 401819977733820760719360),
  ((1, 0, 0, 1, 3), 2154723942276867314155520),
  ((1, 0, 0, 2, 2), 3840253905151654069534720),
  ((1, 0, 0, 3, 1), 3276003417492792803328000),
  ((1, 0, 0, 4, 0), 928480959552661026242560),
  ((1, 0, 1, 0, 3), 1424404955230889752657920),
  ((1, 0, 1, 1, 2), 4029329077389375454576640),
  ((1, 0, 1, 2, 1), 5218038790988445725491200),
  ((1, 0, 1, 3, 0), 2013118403036666543472640),
  ((1, 0, 2, 0, 2), -298235316594891858903040),
  ((1, 0, 2, 1, 1), -1351481252738873446891520),
  ((1, 0, 2, 2, 0), -872224614638579770982400),
  ((1, 0, 3, 0, 1), -1119852824928325017272320),
  ((1, 0, 3, 1, 0), -1931297957526313715630080),
  ((1, 0, 4, 0, 0), 312723493571458540503040),
  ((1, 1, 0, 0, 3), 2382727219021561127239680),
  ((1, 1, 0, 1, 2), 8474178725250349578321920),
  ((1, 1, 0, 2, 1), 10618310960275339849236480),
  ((1, 1, 0, 3, 0), 3940807948819017918054400),
  ((1, 1, 1, 0, 2), 2689964808517115308933120),
  ((1, 1, 1, 1, 1), 6839551107408051159695360),
  ((1, 1, 1, 2, 0), 3794566535757739484774400),
  ((1, 1, 2, 0, 1), -2419758522912216144936960),
  ((1, 1, 2, 1, 0), -3624457031229062240010240),
  ((1, 1, 3, 0, 0), -1744333824021768269987840),
  ((1, 2, 0, 0, 2), 3942462846407938458255360),
  ((1, 2, 0, 1, 1), 9641921068172387187425280),
  ((1, 2, 0, 2, 0), 5227947552741850546176000),
  ((1, 2, 1, 0, 1), 2384248094822646195159040),
  ((1, 2, 1, 1, 0), 2024159141511240100085760),
  ((1, 2, 2, 0, 0), -2359593667617556801781760),
  ((1, 3, 0, 0, 1), 2920298609143481067110400),
  ((1, 3, 0, 1, 0), 2970893982258132368752640),
  ((1, 3, 1, 0, 0), -33549667017451152343040),
  ((1, 4, 0, 0, 0), 514302047197639179304960),
  ((2, 0, 0, 0, 3), 1351083986809225792716800),
  ((2, 0, 0, 1, 2), 4977897637268670476451840),
  ((2, 0, 0, 2, 1), 6209200841685485611909120),
  ((2, 0, 0, 3, 0), 2291685565373234188124160),
  ((2, 0, 1, 0, 2), 1892721644543040825589760),
  ((2, 0, 1, 1, 1), 5010194489184991922094080),
  ((2, 0, 1, 2, 0), 2820452562051352913510400),
  ((2, 0, 2, 0, 1), -1053245936143981587988480),
  ((2, 0, 2, 1, 0), -1450655708722884635525120),
  ((2, 0, 3, 0, 0), -1371371545062151206993920),
  ((2, 1, 0, 0, 2), 4900087896718007887462400),
  ((2, 1, 0, 1, 1), 11951257822416846045839360),
  ((2, 1, 0, 2, 0), 6474808996708239975383040),
  ((2, 1, 1, 0, 1), 4149586298890935850762240),
  ((2, 1, 1, 1, 0), 4110974599109129755688960),
  ((2, 1, 2, 0, 0), -2414577769772954167541760),
  ((2, 2, 0, 0, 1), 5699458221764448729169920),
  ((2, 2, 0, 1, 0), 5898280401979145681633280),
  ((2, 2, 1, 0, 0), 832035094099917002506240),
  ((2, 3, 0, 0, 0), 1510744677686391835197440),
  ((3, 0, 0, 0, 2), 1967514438036554524917760),
  ((3, 0, 0, 1, 1), 4754981866720265806807040),
  ((3, 0, 0, 2, 0), 2564309269420178554224640),
  ((3, 0, 1, 0, 1), 2078315229761300731002880),
  ((3, 0, 1, 1, 0), 2149467757098032032645120),
  ((3, 0, 2, 0, 0), -616021827100595894353920),
  ((3, 1, 0, 0, 1), 4700779950465892105584640),
  ((3, 1, 0, 1, 0), 4894081599359103407226880),
  ((3, 1, 1, 0, 0), 1357454299775774553538560),
  ((3, 2, 0, 0, 0), 2032367527397947544698880),
  ((4, 0, 0, 0, 1), 1393733714341855640944640),
  ((4, 0, 0, 1, 0), 1452238220028198466355200),
  ((4, 0, 1, 0, 0), 555155071108690833571840),
  ((4, 1, 0, 0, 0), 1271845812063078677217280),
  ((5, 0, 0, 0, 0), 302148545142908258353152)
]


private theorem polynomial7_degree : ∀ t ∈ polynomial7, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial8 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 17557945764164893346365440),
  ((0, 0, 0, 2, 3), 31483551928514527960760320),
  ((0, 0, 0, 3, 2), 21731551955527978650173440),
  ((0, 0, 0, 4, 1), 9297414399969050471956480),
  ((0, 0, 0, 5, 0), 2371943436698309144608768),
  ((0, 0, 1, 0, 4), 19124514589725769680814080),
  ((0, 0, 1, 1, 3), 62916784828483841776680960),
  ((0, 0, 1, 2, 2), 56471861322025788873113600),
  ((0, 0, 1, 3, 1), 33937121236187110252216320),
  ((0, 0, 1, 4, 0), 16162283229326270560993280),
  ((0, 0, 2, 0, 3), 32397030596910954074603520),
  ((0, 0, 2, 1, 2), 52951440562668755935559680),
  ((0, 0, 2, 2, 1), 63398617083623057548902400),
  ((0, 0, 2, 3, 0), 55006800712737106291589120),
  ((0, 0, 3, 0, 2), 20693033431829783500554240),
  ((0, 0, 3, 1, 1), 73086420217299356551741440),
  ((0, 0, 3, 2, 0), 101160640440688319240601600),
  ((0, 0, 4, 0, 1), 35849363050405532469821440),
  ((0, 0, 4, 1, 0), 92098500070438269689528320),
  ((0, 0, 5, 0, 0), 32253748543706087299219456),
  ((0, 1, 0, 0, 4), 14424808113043140677468160),
  ((0, 1, 0, 1, 3), 58678742977214045245931520),
  ((0, 1, 0, 2, 2), 59546051326183273209528320),
  ((0, 1, 0, 3, 1), 26552404701488897757020160),
  ((0, 1, 0, 4, 0), 4716771233325406575656960),
  ((0, 1, 1, 0, 3), 50384234223996831101091840),
  ((0, 1, 1, 1, 2), 67670021611729478809026560),
  ((0, 1, 1, 2, 1), 26632415406165871453798400),
  ((0, 1, 1, 3, 0), 14680408182767753195683840),
  ((0, 1, 2, 0, 2), 8362127475594933011742720),
  ((0, 1, 2, 1, 1), -1717661567311664570695680),
  ((0, 1, 2, 2, 0), 47131815175783621381324800),
  ((0, 1, 3, 0, 1), 8972895252125732055285760),
  ((0, 1, 3, 1, 0), 83933652271552515046113280),
  ((0, 1, 4, 0, 0), 47822549525347614096097280),
  ((0, 2, 0, 0, 3), 34707880950553944124293120),
  ((0, 2, 0, 1, 2), 74438728481812450985902080),
  ((0, 2, 0, 2, 1), 48394740264038925703577600),
  ((0, 2, 0, 3, 0), 6624290843972536442552320),
  ((0, 2, 1, 0, 2), 33736229995266970453278720),
  ((0, 2, 1, 1, 1), 14696835600948392173240320),
  ((0, 2, 1, 2, 0), -6297601413312729527091200),
  ((0, 2, 2, 0, 1), -21245264155266262614671360),
  ((0, 2, 2, 1, 0), -6760095595521317619630080),
  ((0, 2, 3, 0, 0), 11618646522823801632194560),
  ((0, 3, 0, 0, 2), 33143829839772920850677760),
  ((0, 3, 0, 1, 1), 47454675237134888872181760),
  ((0, 3, 0, 2, 0), 9990583694793146242170880),
  ((0, 3, 1, 0, 1), 15040742888201159819919360),
  ((0, 3, 1, 1, 0), -6473173000593065556049920),
  ((0, 3, 2, 0, 0), -9964961386503746292285440),
  ((0, 4, 0, 0, 1), 17319561211995952911482880),
  ((0, 4, 0, 1, 0), 8117901332350746194083840),
  ((0, 4, 1, 0, 0), -652810696458710936453120),
  ((0, 5, 0, 0, 0), 2213917728479455013240832),
  ((1, 0, 0, 0, 4), 12858239287482264343019520),
  ((1, 0, 0, 1, 3), 57266062360124113069015040),
  ((1, 0, 0, 2, 2), 60570781327569101321666560),
  ((1, 0, 0, 3, 1), 24090832523256160258621440),
  ((1, 0, 0, 4, 0), 901600567991785247211520),
  ((1, 0, 1, 0, 3), 45580958567388472085053440),
  ((1, 0, 1, 1, 2), 54925735107193467788328960),
  ((1, 0, 1, 2, 1), -6755857514194209760870400),
  ((1, 0, 1, 3, 0), -17097322898134399933480960),
  ((1, 0, 2, 0, 2), -9543530131036539484897280),
  ((1, 0, 2, 1, 1), -75376635640381575979335680),
  ((1, 0, 2, 2, 0), -38318220206310157398835200),
  ((1, 0, 3, 0, 1), -35835290397706400552714240),
  ((1, 0, 3, 1, 0), -10886463731847672857886720),
  ((1, 0, 4, 0, 0), 10007151794286673296097280),
  ((1, 1, 0, 0, 3), 76247271008689956071669760),
  ((1, 1, 0, 1, 2), 178626296540279438196080640),
  ((1, 1, 0, 2, 1), 120304828358169398911959040),
  ((1, 1, 0, 3, 0), 9466334517303707571322880),
  ((1, 1, 1, 0, 2), 86078873872547689885859840),
  ((1, 1, 1, 1, 1), 32000544985337901917143040),
  ((1, 1, 1, 2, 0), -69498791990125518441676800),
  ((1, 1, 2, 0, 1), -77432272733190916637982720),
  ((1, 1, 2, 1, 0), -141719336052709872799580160),
  ((1, 1, 3, 0, 0), -55818682368696584639610880),
  ((1, 2, 0, 0, 2), 126158811085054030664171520),
  ((1, 2, 0, 1, 1), 192418706607920534121349120),
  ((1, 2, 0, 2, 0), 39140104213084270755840000),
  ((1, 2, 1, 0, 1), 76295939034324678245089280),
  ((1, 2, 1, 1, 0), -43120451099581976055644160),
  ((1, 2, 2, 0, 0), -75506997363761817657016320),
  ((1, 3, 0, 0, 1), 93449555492591394147532800),
  ((1, 3, 0, 1, 0), 46997509043850899462553600),
  ((1, 3, 1, 0, 0), -1073589344558436874977280),
  ((1, 4, 0, 0, 0), 16457665510324453737758720),
  ((2, 0, 0, 0, 3), 43234687577895225366937600),
  ((2, 0, 0, 1, 2), 109929908508987380832665600),
  ((2, 0, 0, 2, 1), 81329195157811967568117760),
  ((2, 0, 0, 3, 0), 9160443494558205036462080),
  ((2, 0, 1, 0, 2), 60567092625377306418872320),
  ((2, 0, 1, 1, 1), 46459241870352459937873920),
  ((2, 0, 1, 2, 0), -33559787924646959828172800),
  ((2, 0, 2, 0, 1), -33703869956607410815631360),
  ((2, 0, 2, 1, 0), -89036325502549412104110080),
  ((2, 0, 3, 0, 0), -43883889441988838623805440),
  ((2, 1, 0, 0, 2), 156802812694976252398796800),
  ((2, 1, 0, 1, 1), 257613505940924510345625600),
  ((2, 1, 0, 2, 0), 65369646608355324508241920),
  ((2, 1, 1, 0, 1), 132786761564509947224391680),
  ((2, 1, 1, 1, 0), -11490895046988457270312960),
  ((2, 1, 2, 0, 0), -77266488632734533361336320),
  ((2, 2, 0, 0, 1), 182382663096462359333437440),
  ((2, 2, 0, 1, 0), 107685047937265002946232320),
  ((2, 2, 1, 0, 0), 26625123011197344080199680),
  ((2, 3, 0, 0, 0), 48343829685964538726318080),
  ((3, 0, 0, 0, 2), 62960462017169744797368320),
  ((3, 0, 0, 1, 1), 109332753543705064604958720),
  ((3, 0, 0, 2, 0), 32782041595340917540126720),
  ((3, 0, 1, 0, 1), 66506087352361623392092160),
  ((3, 0, 1, 1, 0), 14678785646349443902996480),
  ((3, 0, 2, 0, 0), -19712698467219068619325440),
  ((3, 1, 0, 0, 1), 150424958414908547378708480),
  ((3, 1, 0, 1, 0), 100024574386158047372247040),
  ((3, 1, 1, 0, 0), 43438537592824785713233920),
  ((3, 2, 0, 0, 0), 65035760876734321430364160),
  ((4, 0, 0, 0, 1), 44599478858939380510228480),
  ((4, 0, 0, 1, 0), 32118292658190228798832640),
  ((4, 0, 1, 0, 0), 17764962275478106674298880),
  ((4, 1, 0, 0, 0), 40699065986018517670952960),
  ((5, 0, 0, 0, 0), 9668753444573064267300864)
]


private theorem polynomial8_degree : ∀ t ∈ polynomial8, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial9 : Polynomial := [
  ((0, 0, 0, 0, 5), 144142593130523280961175552),
  ((0, 0, 0, 1, 4), 597222182886110234599751680),
  ((0, 0, 0, 2, 3), 1010058683099406774493511680),
  ((0, 0, 0, 3, 2), 885403791235617561551831040),
  ((0, 0, 0, 4, 1), 407355162068725136527196160),
  ((0, 0, 0, 5, 0), 75902189974345892627480576),
  ((0, 0, 1, 0, 4), 901327741998379189414133760),
  ((0, 0, 1, 1, 3), 3025891707549890008244551680),
  ((0, 0, 1, 2, 2), 3894008134490694893541785600),
  ((0, 0, 1, 3, 1), 2303211562586581165366312960),
  ((0, 0, 1, 4, 0), 517193063338440657951784960),
  ((0, 0, 2, 0, 3), 2528439178527577489549557760),
  ((0, 0, 2, 1, 2), 6598413613097571549823631360),
  ((0, 0, 2, 2, 1), 5870088614491008244331315200),
  ((0, 0, 2, 3, 0), 1760217622807587401330851840),
  ((0, 0, 3, 0, 2), 3893023768564102290976276480),
  ((0, 0, 3, 1, 1), 7063686727984838964957675520),
  ((0, 0, 3, 2, 0), 3237140494102026215699251200),
  ((0, 0, 4, 0, 1), 3153889692302975503454699520),
  ((0, 0, 4, 1, 0), 2947152002254024630064906240),
  ((0, 0, 5, 0, 0), 1032119953398594793575022592),
  ((0, 1, 0, 0, 4), 259933229180216501883371520),
  ((0, 1, 0, 1, 3), 834259021172737498121502720),
  ((0, 1, 0, 2, 2), 1066482255265062128357212160),
  ((0, 1, 0, 3, 1), 659725006148106415243264000),
  ((0, 1, 0, 4, 0), 150936679466413010421022720),
  ((0, 1, 1, 0, 3), 1141269492131817398699294720),
  ((0, 1, 1, 1, 2), 2528285242334109558447800320),
  ((0, 1, 1, 2, 1), 1934336732123729827463168000),
  ((0, 1, 1, 3, 0), 469773061848568102261882880),
  ((0, 1, 2, 0, 2), 2577728883072462510033469440),
  ((0, 1, 2, 1, 1), 4001332723957534089082306560),
  ((0, 1, 2, 2, 0), 1508218085625075884202393600),
  ((0, 1, 3, 0, 1), 3204209493656259015034798080),
  ((0, 1, 3, 1, 0), 2685876872689680481475624960),
  ((0, 1, 4, 0, 0), 1530321584811123651075112960),
  ((0, 2, 0, 0, 3), 235269973253513814380380160),
  ((0, 2, 0, 1, 2), 659003747897916204316098560),
  ((0, 2, 0, 2, 1), 673554221611619138823782400),
  ((0, 2, 0, 3, 0), 211977307007121166161674240),
  ((0, 2, 1, 0, 2), 208813130025646800964157440),
  ((0, 2, 1, 1, 1), 18826310558492110943682560),
  ((0, 2, 1, 2, 0), -201523245226007344866918400),
  ((0, 2, 2, 0, 1), 217770806611282276510597120),
  ((0, 2, 2, 1, 0), -216323059056682163828162560),
  ((0, 2, 3, 0, 0), 371796688730361652230225920),
  ((0, 3, 0, 0, 2), 305756890731762675026493440),
  ((0, 3, 0, 1, 1), 655704035784669173058109440),
  ((0, 3, 0, 2, 0), 319698678233380679749468160),
  ((0, 3, 1, 0, 1), -78226878156901324234424320),
  ((0, 3, 1, 1, 0), -207141536018978097793597440),
  ((0, 3, 2, 0, 0), -318878764368119881353134080),
  ((0, 4, 0, 0, 1), 266668008248595871600476160),
  ((0, 4, 0, 1, 0), 259772842635223878210682880),
  ((0, 4, 1, 0, 0), -20889942286678749966499840),
  ((0, 5, 0, 0, 0), 70845367311342560423706624),
  ((1, 0, 0, 0, 4), 46135058240828939373117440),
  ((1, 0, 0, 1, 3), 103714792380353328080486400),
  ((1, 0, 0, 2, 2), 123973628856517873295687680),
  ((1, 0, 0, 3, 1), 111896154001948165202247680),
  ((1, 0, 0, 4, 0), 28851218175737127910768640),
  ((1, 0, 1, 0, 3), -163933462842628461433978880),
  ((1, 0, 1, 1, 2), -1027895418952901621952020480),
  ((1, 0, 1, 2, 1), -1334276766829032392936652800),
  ((1, 0, 1, 3, 0), -547114332740300797871390720),
  ((1, 0, 2, 0, 2), -456051924467485610931650560),
  ((1, 0, 2, 1, 1), -1728576429374793512847933440),
  ((1, 0, 2, 2, 0), -1226183046601925036762726400),
  ((1, 0, 3, 0, 1), 67093068471044682106798080),
  ((1, 0, 3, 1, 0), -348366839419125531452375040),
  ((1, 0, 4, 0, 0), 320228857417173545475112960),
  ((1, 1, 0, 0, 3), 116300759117400578719744000),
  ((1, 1, 0, 1, 2), 551260043783259738509148160),
  ((1, 1, 0, 2, 1), 812896581888702087524515840),
  ((1, 1, 0, 3, 0), 302922704553718642282332160),
  ((1, 1, 1, 0, 2), -1889933749599391178471505920),
  ((1, 1, 1, 1, 1), -4023010033921309498912276480),
  ((1, 1, 1, 2, 0), -2223961343684016590133657600),
  ((1, 1, 2, 0, 1), -3918213117428490728909045760),
  ((1, 1, 2, 1, 0), -4535018753686715929586565120),
  ((1, 1, 3, 0, 0), -1786197835798290708467548160),
  ((1, 2, 0, 0, 2), 1015582022044935130017955840),
  ((1, 2, 0, 1, 1), 2388772088133416929051279360),
  ((1, 2, 0, 2, 0), 1252483334818696664186880000),
  ((1, 2, 1, 0, 1), -1195488891091183313103093760),
  ((1, 2, 1, 1, 0), -1379854435186623233780613120),
  ((1, 2, 2, 0, 0), -2416223915640378165024522240),
  ((1, 3, 0, 0, 1), 1478015458368527316360888320),
  ((1, 3, 0, 1, 0), 1503920289403228782801715200),
  ((1, 3, 1, 0, 0), -34354859025869979999272960),
  ((1, 4, 0, 0, 0), 526645296330382519608279040),
  ((2, 0, 0, 0, 3), 104856083218705129385492480),
  ((2, 0, 0, 1, 2), 538822599014323429331435520),
  ((2, 0, 0, 2, 1), 764310515730640123839119360),
  ((2, 0, 0, 3, 0), 293134191825862561166786560),
  ((2, 0, 1, 0, 2), -1107938524910432248670453760),
  ((2, 0, 1, 1, 1), -2105814546155941828325539840),
  ((2, 0, 1, 2, 0), -1073913213588702714501529600),
  ((2, 0, 2, 0, 1), -2645688612521182826992762880),
  ((2, 0, 2, 1, 0), -2849162416081581187331522560),
  ((2, 0, 3, 0, 0), -1404284462143642835961774080),
  ((2, 1, 0, 0, 2), 1698584685014013330094817280),
  ((2, 1, 0, 1, 1), 3937961774302976849205002240),
  ((2, 1, 0, 2, 0), 2091828691467370384263741440),
  ((2, 1, 1, 0, 1), -347939451215345911972495360),
  ((2, 1, 1, 1, 0), -367708641503630632650014720),
  ((2, 1, 2, 0, 0), -2472527636247505067562762240),
  ((2, 2, 0, 0, 1), 3344124577722555254618193920),
  ((2, 2, 0, 1, 0), 3445921533992480094279434240),
  ((2, 2, 1, 0, 0), 852003936358315010566389760),
  ((2, 3, 0, 0, 0), 1547002549950865239242178560),
  ((3, 0, 0, 0, 2), 878030807218498396561080320),
  ((3, 0, 0, 1, 1), 1984184627040872136127283200),
  ((3, 0, 0, 2, 0), 1049025331050909361284055040),
  ((3, 0, 1, 0, 1), 433291046686775778455060480),
  ((3, 0, 1, 1, 0), 469721140683182204895887360),
  ((3, 0, 2, 0, 0), -630806350951010195818414080),
  ((3, 1, 0, 0, 1), 3101815936123733329471078400),
  ((3, 1, 0, 1, 0), 3200786380357057515911905280),
  ((3, 1, 1, 0, 0), 1390033202970393142823485440),
  ((3, 2, 0, 0, 0), 2081144348055498285771653120),
  ((4, 0, 0, 0, 1), 997831058150679794952437760),
  ((4, 0, 0, 1, 0), 1027785365062087321562644480),
  ((4, 0, 1, 0, 0), 568478792815299413577564160),
  ((4, 1, 0, 0, 0), 1302370111552592565470494720),
  ((5, 0, 0, 0, 0), 309400110226338056553627648)
]


private theorem polynomial9_degree : ∀ t ∈ polynomial9, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial10 : Polynomial := [
  ((0, 0, 0, 0, 5), 4612562980176744990757617664),
  ((0, 0, 0, 1, 4), 19111109852355527507192053760),
  ((0, 0, 0, 2, 3), 32321877859181016783792373760),
  ((0, 0, 0, 3, 2), 28332921319539761969658593280),
  ((0, 0, 0, 4, 1), 13035365186199204368870277120),
  ((0, 0, 0, 5, 0), 2428870079179068564079378432),
  ((0, 0, 1, 0, 4), 15159404803827330060596019200),
  ((0, 0, 1, 1, 3), 50073703998883893381200609280),
  ((0, 0, 1, 2, 2), 64287708213555404269399572480),
  ((0, 0, 1, 3, 1), 38641723465416469289096970240),
  ((0, 0, 1, 4, 0), 8736708504226844573800857600),
  ((0, 0, 2, 0, 3), 19754894391229233260008570880),
  ((0, 0, 2, 1, 2), 48874726345271946857624371200),
  ((0, 0, 2, 2, 1), 42400978907140927801870254080),
  ((0, 0, 2, 3, 0), 12049899855145193317009981440),
  ((0, 0, 3, 0, 2), 12828256505618731311741009920),
  ((0, 0, 3, 1, 1), 20853921517979903039645941760),
  ((0, 0, 3, 2, 0), 7944278259849231302876200960),
  ((0, 0, 4, 0, 1), 4012832506180585863952465920),
  ((0, 0, 4, 1, 0), 2494258504997174875479080960),
  ((0, 0, 5, 0, 0), 195136900762752777401139200),
  ((0, 1, 0, 0, 4), 8317863333766928060267888640),
  ((0, 1, 0, 1, 3), 26696288677527599939888087040),
  ((0, 1, 0, 2, 2), 34127432168481988107430789120),
  ((0, 1, 0, 3, 1), 21111200196739405287784448000),
  ((0, 1, 0, 4, 0), 4829973742925216333472727040),
  ((0, 1, 1, 0, 3), 20121124019987487638704619520),
  ((0, 1, 1, 1, 2), 49272724577877908751311175680),
  ((0, 1, 1, 2, 1), 43955733024198910639802941440),
  ((0, 1, 1, 3, 0), 12363132262436587912707440640),
  ((0, 1, 2, 0, 2), 19091038547896677293254246400),
  ((0, 1, 2, 1, 1), 31330275714713611515000258560),
  ((0, 1, 2, 2, 0), 11008683467267437426659819520),
  ((0, 1, 3, 0, 1), 8159491444544622814497341440),
  ((0, 1, 3, 1, 0), 3935743431425565740603801600),
  ((0, 1, 4, 0, 0), -72001145423372833322434560),
  ((0, 2, 0, 0, 3), 7528639144112442060172165120),
  ((0, 2, 0, 1, 2), 21088119932733318538115153920),
  ((0, 2, 0, 2, 1), 21553735091571812442361036800),
  ((0, 2, 0, 3, 0), 6783273824227877317173575680),
  ((0, 2, 1, 0, 2), 19590322433129310895713812480),
  ((0, 2, 1, 1, 1), 38521574379070544639919390720),
  ((0, 2, 1, 2, 0), 16815361433483029109119385600),
  ((0, 2, 2, 0, 1), 18931251945941233744205578240),
  ((0, 2, 2, 1, 0), 14797952317993397573365268480),
  ((0, 2, 3, 0, 0), 3554884230015187134174986240),
  ((0, 3, 0, 0, 2), 9784220503416405600847790080),
  ((0, 3, 0, 1, 1), 20982529145109413537859502080),
  ((0, 3, 0, 2, 0), 10230357703468181751982981120),
  ((0, 3, 1, 0, 1), 22396617283386015874023424000),
  ((0, 3, 1, 1, 0), 20748460054148010960129884160),
  ((0, 3, 2, 0, 0), 9550151412455003023118172160),
  ((0, 4, 0, 0, 1), 8533376263955067891215237120),
  ((0, 4, 0, 1, 0), 8312730964327164102741852160),
  ((0, 4, 1, 0, 0), 8092085664699260314268467200),
  ((0, 5, 0, 0, 0), 2267051753962961933558611968),
  ((1, 0, 0, 0, 4), 1476321863706526059939758080),
  ((1, 0, 0, 1, 3), 3318873356171306498575564800),
  ((1, 0, 0, 2, 2), 3967156123408571945462005760),
  ((1, 0, 0, 3, 1), 3580676928062341286471925760),
  ((1, 0, 0, 4, 0), 923238981623588093144596480),
  ((1, 0, 1, 0, 3), 732459257516508757392097280),
  ((1, 0, 1, 1, 2), 795996465211923787373608960),
  ((1, 0, 1, 2, 1), 3109508234115965675865374720),
  ((1, 0, 1, 3, 0), 626464814582789191394918400),
  ((1, 0, 2, 0, 2), -302692421062839348714536960),
  ((1, 0, 2, 1, 1), 98786875487513911062691840),
  ((1, 0, 2, 2, 0), -1815467845012819055308963840),
  ((1, 0, 3, 0, 1), 267652864366902173184819200),
  ((1, 0, 3, 1, 0), -2105547157137568020708720640),
  ((1, 0, 4, 0, 0), -1119686794660509553650565120),
  ((1, 1, 0, 0, 3), 3721624291756818519031808000),
  ((1, 1, 0, 1, 2), 17640321401064311632292741120),
  ((1, 1, 0, 2, 1), 26012690620438466800784506880),
  ((1, 1, 0, 3, 0), 9693526545718996553034629120),
  ((1, 1, 1, 0, 2), 24115769926858167707490058240),
  ((1, 1, 1, 1, 1), 61646616234954307191963648000),
  ((1, 1, 1, 2, 0), 31355136628011586854301204480),
  ((1, 1, 2, 0, 1), 37530846308096139484473589760),
  ((1, 1, 2, 1, 0), 34655384835017562822792970240),
  ((1, 1, 3, 0, 0), 10593307787312995387037450240),
  ((1, 2, 0, 0, 2), 32498624705437924160574586880),
  ((1, 2, 0, 1, 1), 76440706820269341729640939520),
  ((1, 2, 0, 2, 0), 40079466714198293253980160000),
  ((1, 2, 1, 0, 1), 87884164229662835138132705280),
  ((1, 2, 1, 1, 0), 88191818124773391276452085760),
  ((1, 2, 2, 0, 0), 44249736009941973707385733120),
  ((1, 3, 0, 0, 1), 47296494667792874123548426240),
  ((1, 3, 0, 1, 0), 48125449260903321049654886400),
  ((1, 3, 1, 0, 0), 48954403854013767975761346560),
  ((1, 4, 0, 0, 0), 16852649482572240627464929280),
  ((2, 0, 0, 0, 3), 3355394662998564140335759360),
  ((2, 0, 0, 1, 2), 17242323168458349738605936640),
  ((2, 0, 0, 2, 1), 24457936503380483962851819520),
  ((2, 0, 0, 3, 0), 9380294138427601957337169920),
  ((2, 0, 1, 0, 2), 24418462347921007056204595200),
  ((2, 0, 1, 1, 1), 61547829359466793280900956160),
  ((2, 0, 1, 2, 0), 33170604473024405909610168320),
  ((2, 0, 2, 0, 1), 37129367011545786224696360960),
  ((2, 0, 2, 1, 0), 37813705570723914853856051200),
  ((2, 0, 3, 0, 0), 12832681376634014494338580480),
  ((2, 1, 0, 0, 2), 54354709920448426563034152960),
  ((2, 1, 0, 1, 1), 126014776777695259174560071680),
  ((2, 1, 0, 2, 0), 66938518126955852296439726080),
  ((2, 1, 1, 0, 1), 143320133714493665223051837440),
  ((2, 1, 1, 1, 0), 147754407993080670641371217920),
  ((2, 1, 2, 0, 0), 76094341135833838029845299200),
  ((2, 2, 0, 0, 1), 107011986487121768147782205440),
  ((2, 2, 0, 1, 0), 110269489087759363016941895680),
  ((2, 2, 1, 0, 0), 113526991688396957886101585920),
  ((2, 3, 0, 0, 0), 49504081598427687655749713920),
  ((3, 0, 0, 0, 2), 28096985830991948689954570240),
  ((3, 0, 0, 1, 1), 63493908065307908356073062400),
  ((3, 0, 0, 2, 0), 33568810593629099561089761280),
  ((3, 0, 1, 0, 1), 70793844468631919332236984320),
  ((3, 0, 1, 1, 0), 73293801614904503858343444480),
  ((3, 0, 2, 0, 0), 37896879380588544192224952320),
  ((3, 1, 0, 0, 1), 99258109955959466543074508800),
  ((3, 1, 0, 1, 0), 102425164171425840509180968960),
  ((3, 1, 1, 0, 0), 105592218386892214475287429120),
  ((3, 2, 0, 0, 0), 66596619137775945144692899840),
  ((4, 0, 0, 0, 1), 31930593860821753438478008320),
  ((4, 0, 0, 1, 0), 32889131681986794290004623360),
  ((4, 0, 1, 0, 0), 33847669503151835141531238400),
  ((4, 1, 0, 0, 0), 41675843569682962095055831040),
  ((5, 0, 0, 0, 0), 9900803527242817809716084736)
]


private theorem polynomial10_degree : ∀ t ∈ polynomial10, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial11 : Polynomial := [
  ((0, 0, 0, 0, 5), 147602015365655839704243765248),
  ((0, 0, 0, 1, 4), 611555515275376880230145720320),
  ((0, 0, 0, 2, 3), 1034300091493792537081355960320),
  ((0, 0, 0, 3, 2), 906653482225272383029074984960),
  ((0, 0, 0, 4, 1), 417131685958374539803848867840),
  ((0, 0, 0, 5, 0), 77723842533730194050540109824),
  ((0, 0, 1, 0, 4), 266171626680541697928572436480),
  ((0, 0, 1, 1, 3), 854281237680883198076418785280),
  ((0, 0, 1, 2, 2), 1092077829391423619437785251840),
  ((0, 0, 1, 3, 1), 675558406295660969209102336000),
  ((0, 0, 1, 4, 0), 154559159773606922671127265280),
  ((0, 0, 2, 0, 3), 190741986493954449261891420160),
  ((0, 0, 2, 1, 2), 535304367831537763068831334400),
  ((0, 0, 2, 2, 1), 559747389157099019524699586560),
  ((0, 0, 2, 3, 0), 176453270465244675725936558080),
  ((0, 0, 3, 0, 2), 260164049053875390836742553600),
  ((0, 0, 3, 1, 1), 583977783272968474350730608640),
  ((0, 0, 3, 2, 0), 291472901925959670873068666880),
  ((0, 0, 4, 0, 1), 288268581423093894065097277440),
  ((0, 0, 4, 1, 0), 288770700430949639713948958720),
  ((0, 0, 5, 0, 0), 93553483893719454861561430016),
  ((0, 1, 0, 0, 4), 266171626680541697928572436480),
  ((0, 1, 0, 1, 3), 854281237680883198076418785280),
  ((0, 1, 0, 2, 2), 1092077829391423619437785251840),
  ((0, 1, 0, 3, 1), 675558406295660969209102336000),
  ((0, 1, 0, 4, 0), 154559159773606922671127265280),
  ((0, 1, 1, 0, 3), 381483972987908898523782840320),
  ((0, 1, 1, 1, 2), 1070608735663075526137662668800),
  ((0, 1, 1, 2, 1), 1119494778314198039049399173120),
  ((0, 1, 1, 3, 0), 352906540930489351451873116160),
  ((0, 1, 2, 0, 2), 780492147161626172510227660800),
  ((0, 1, 2, 1, 1), 1751933349818905423052191825920),
  ((0, 1, 2, 2, 0), 874418705777879012619206000640),
  ((0, 1, 3, 0, 1), 1153074325692375576260389109760),
  ((0, 1, 3, 1, 0), 1155082801723798558855795834880),
  ((0, 1, 4, 0, 0), 467767419468597274307807150080),
  ((0, 2, 0, 0, 3), 240916452611598145925509283840),
  ((0, 2, 0, 1, 2), 674819837847466193219684925440),
  ((0, 2, 0, 2, 1), 689719522930297998155553177600),
  ((0, 2, 0, 3, 0), 217064762375292074149554421760),
  ((0, 2, 1, 0, 2), 833423154217075760900614389760),
  ((0, 2, 1, 1, 1), 1839396499189438181912965283840),
  ((0, 2, 1, 2, 0), 910317250362901157809592729600),
  ((0, 2, 2, 0, 1), 1710619221301806696240963911680),
  ((0, 2, 2, 1, 0), 1706074076244209214934073999360),
  ((0, 2, 3, 0, 0), 911712924264520255489420820480),
  ((0, 3, 0, 0, 2), 313095056109324979227129282560),
  ((0, 3, 0, 1, 1), 671440932643501233211504066560),
  ((0, 3, 0, 2, 0), 327371446510981816063455395840),
  ((0, 3, 1, 0, 1), 1115089791218862239961149603840),
  ((0, 3, 1, 1, 0), 1101982549040821312156556328960),
  ((0, 3, 2, 0, 0), 864069094919171669237033861120),
  ((0, 4, 0, 0, 1), 273068040446562172518887587840),
  ((0, 4, 0, 1, 0), 266007390858469251287739269120),
  ((0, 4, 1, 0, 0), 399115762356344015067734343680),
  ((0, 5, 0, 0, 0), 72545656126814781873875582976),
  ((1, 0, 0, 0, 4), 47242299638608833918072258560),
  ((1, 0, 0, 1, 3), 106203947397481807954418073600),
  ((1, 0, 0, 2, 2), 126948995949074302254784184320),
  ((1, 0, 0, 3, 1), 114581661697994921167101624320),
  ((1, 0, 0, 4, 0), 29543647411954818980627087360),
  ((1, 0, 1, 0, 3), 119091977336218192609017856000),
  ((1, 0, 1, 1, 2), 564490284834057972233367715840),
  ((1, 0, 1, 2, 1), 832406099854030937625104220160),
  ((1, 0, 1, 3, 0), 310192849463007889697108131840),
  ((1, 0, 2, 0, 2), 1062601518142040166668466913280),
  ((1, 0, 2, 1, 1), 2509409358322758604328670330880),
  ((1, 0, 2, 2, 0), 1321857383055386331577445253120),
  ((1, 0, 3, 0, 1), 1658521182946564985492802109440),
  ((1, 0, 3, 1, 0), 1699839182227883801688208834560),
  ((1, 0, 4, 0, 0), 646262019498389163252813660160),
  ((1, 1, 0, 0, 3), 119091977336218192609017856000),
  ((1, 1, 0, 1, 2), 564490284834057972233367715840),
  ((1, 1, 0, 2, 1), 832406099854030937625104220160),
  ((1, 1, 0, 3, 0), 310192849463007889697108131840),
  ((1, 1, 1, 0, 2), 2125203036284080333336933826560),
  ((1, 1, 1, 1, 1), 5018818716645517208657340661760),
  ((1, 1, 1, 2, 0), 2643714766110772663154890506240),
  ((1, 1, 2, 0, 1), 4975563548839694956478406328320),
  ((1, 1, 2, 1, 0), 5099517546683651405064626503680),
  ((1, 1, 3, 0, 0), 2585048077993556653011254640640),
  ((1, 2, 0, 0, 2), 1039955990574013573138386780160),
  ((1, 2, 0, 1, 1), 2446102618248618935348510064640),
  ((1, 2, 0, 2, 0), 1282542934854345384127365120000),
  ((1, 2, 1, 0, 1), 4830530195262501942939153858560),
  ((1, 2, 1, 1, 0), 4939692740804673876965374033920),
  ((1, 2, 2, 0, 0), 3768748614400509799309340835840),
  ((1, 3, 0, 0, 1), 1513487829369371971953549639680),
  ((1, 3, 0, 1, 0), 1540014376348906273588956364800),
  ((1, 3, 1, 0, 0), 2367401072813906292596172390400),
  ((1, 4, 0, 0, 0), 539284783442311700078877736960),
  ((2, 0, 0, 0, 3), 107372629215954052490744299520),
  ((2, 0, 0, 1, 2), 551754341390667191635389972480),
  ((2, 0, 0, 2, 1), 782653968108175486811258224640),
  ((2, 0, 0, 3, 0), 300169412429683262634789437440),
  ((2, 0, 1, 0, 2), 1739350717454349650017092894720),
  ((2, 0, 1, 1, 1), 4032472856886248293585922293760),
  ((2, 0, 1, 2, 0), 2142032580062587273486071234560),
  ((2, 0, 2, 0, 1), 3528755708658976518818202910720),
  ((2, 0, 2, 1, 0), 3640239204058865537351312998400),
  ((2, 0, 3, 0, 0), 1714469487238955344069446860800),
  ((2, 1, 0, 0, 2), 1739350717454349650017092894720),
  ((2, 1, 0, 1, 1), 4032472856886248293585922293760),
  ((2, 1, 0, 2, 0), 2142032580062587273486071234560),
  ((2, 1, 1, 0, 1), 7057511417317953037636405821440),
  ((2, 1, 1, 1, 0), 7280478408117731074702625996800),
  ((2, 1, 2, 0, 0), 5143408461716866032208340582400),
  ((2, 2, 0, 0, 1), 3424383567587896580729030574080),
  ((2, 2, 0, 1, 0), 3528623650808299616542140661760),
  ((2, 2, 1, 0, 0), 5013069585627596693122884567040),
  ((2, 3, 0, 0, 0), 1584130611149686004983990845440),
  ((3, 0, 0, 0, 2), 899103546591742358078546247680),
  ((3, 0, 0, 1, 1), 2031805058089853067394337996800),
  ((3, 0, 0, 2, 0), 1074201938996131185954872360960),
  ((3, 0, 1, 0, 1), 3176259518590702929378384281600),
  ((3, 0, 1, 1, 0), 3277605253485626896293791006720),
  ((3, 0, 2, 0, 0), 2178364741324992502844086026240),
  ((3, 1, 0, 0, 1), 3176259518590702929378384281600),
  ((3, 1, 0, 1, 0), 3277605253485626896293791006720),
  ((3, 1, 1, 0, 0), 4356729482649985005688172052480),
  ((3, 2, 0, 0, 0), 2131091812408830244630172794880),
  ((4, 0, 0, 0, 1), 1021779003546296110031296266240),
  ((4, 0, 0, 1, 0), 1052452213823577417280147947520),
  ((4, 0, 1, 0, 0), 1333626994229854787041786593280),
  ((4, 1, 0, 0, 0), 1333626994229854787041786593280),
  ((5, 0, 0, 0, 0), 316825712871770169910914711552)
]


private theorem polynomial11_degree : ∀ t ∈ polynomial11, degree t.1 = 5 := by decide +kernel

private theorem polynomial11_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial11 x :=
  eval_nonnegative polynomial11 (by decide +kernel) x hx


private noncomputable def polynomial12 : Polynomial := [
  ((0, 0, 0, 0, 5), 147602015365655839704243765248),
  ((0, 0, 0, 1, 4), 611555515275376880230145720320),
  ((0, 0, 0, 2, 3), 1034300091493792537081355960320),
  ((0, 0, 0, 3, 2), 906653482225272383029074984960),
  ((0, 0, 0, 4, 1), 417131685958374539803848867840),
  ((0, 0, 0, 5, 0), 77723842533730194050540109824),
  ((0, 0, 1, 0, 4), 485100953722474561939072614400),
  ((0, 0, 1, 1, 3), 1602358527964284588198419496960),
  ((0, 0, 1, 2, 2), 2057206662833772936620786319360),
  ((0, 0, 1, 3, 1), 1236535150893327017251103047680),
  ((0, 0, 1, 4, 0), 279574672135259026361627443200),
  ((0, 0, 2, 0, 3), 632156620519335464320274268160),
  ((0, 0, 2, 1, 2), 1563991243048702299443979878400),
  ((0, 0, 2, 2, 1), 1356831325028509689659848130560),
  ((0, 0, 2, 3, 0), 385596795364646186144319406080),
  ((0, 0, 3, 0, 2), 410504208179799401975712317440),
  ((0, 0, 3, 1, 1), 667325488575356897268670136320),
  ((0, 0, 3, 2, 0), 254216904315175401692038430720),
  ((0, 0, 4, 0, 1), 128410640197778747646478909440),
  ((0, 0, 4, 1, 0), 79816272159909596015330590720),
  ((0, 0, 5, 0, 0), 6244380824408088876836454400),
  ((0, 1, 0, 0, 4), 266171626680541697928572436480),
  ((0, 1, 0, 1, 3), 854281237680883198076418785280),
  ((0, 1, 0, 2, 2), 1092077829391423619437785251840),
  ((0, 1, 0, 3, 1), 675558406295660969209102336000),
  ((0, 1, 0, 4, 0), 154559159773606922671127265280),
  ((0, 1, 1, 0, 3), 643875968639599604438547824640),
  ((0, 1, 1, 1, 2), 1576727186492093080041957621760),
  ((0, 1, 1, 2, 1), 1406583456774365140473694126080),
  ((0, 1, 1, 3, 0), 395620232397970813206638100480),
  ((0, 1, 2, 0, 2), 610913233532693673384135884800),
  ((0, 1, 2, 1, 1), 1002568822870835568480008273920),
  ((0, 1, 2, 2, 0), 352277870952557997653114224640),
  ((0, 1, 3, 0, 1), 261103726225427930063914926080),
  ((0, 1, 3, 1, 0), 125943789805618103699321651200),
  ((0, 1, 4, 0, 0), -2304036653547930666317905920),
  ((0, 2, 0, 0, 3), 240916452611598145925509283840),
  ((0, 2, 0, 1, 2), 674819837847466193219684925440),
  ((0, 2, 0, 2, 1), 689719522930297998155553177600),
  ((0, 2, 0, 3, 0), 217064762375292074149554421760),
  ((0, 2, 1, 0, 2), 626890317860137948662841999360),
  ((0, 2, 1, 1, 1), 1232690380130257428477420503040),
  ((0, 2, 1, 2, 0), 538091565871456931491820339200),
  ((0, 2, 2, 0, 1), 605800062270119479814578503680),
  ((0, 2, 2, 1, 0), 473534474175788722347688591360),
  ((0, 2, 3, 0, 0), 113756295360485988293599559680),
  ((0, 3, 0, 0, 2), 313095056109324979227129282560),
  ((0, 3, 0, 1, 1), 671440932643501233211504066560),
  ((0, 3, 0, 2, 0), 327371446510981816063455395840),
  ((0, 3, 1, 0, 1), 716691753068352507968749568000),
  ((0, 3, 1, 1, 0), 663950721732736350724156293120),
  ((0, 3, 2, 0, 0), 305604845198560096739781509120),
  ((0, 4, 0, 0, 1), 273068040446562172518887587840),
  ((0, 4, 0, 1, 0), 266007390858469251287739269120),
  ((0, 4, 1, 0, 0), 258946741270376330056590950400),
  ((0, 5, 0, 0, 0), 72545656126814781873875582976),
  ((1, 0, 0, 0, 4), 266171626680541697928572436480),
  ((1, 0, 0, 1, 3), 854281237680883198076418785280),
  ((1, 0, 0, 2, 2), 1092077829391423619437785251840),
  ((1, 0, 0, 3, 1), 675558406295660969209102336000),
  ((1, 0, 0, 4, 0), 154559159773606922671127265280),
  ((1, 0, 1, 0, 3), 643875968639599604438547824640),
  ((1, 0, 1, 1, 2), 1576727186492093080041957621760),
  ((1, 0, 1, 2, 1), 1406583456774365140473694126080),
  ((1, 0, 1, 3, 0), 395620232397970813206638100480),
  ((1, 0, 2, 0, 2), 610913233532693673384135884800),
  ((1, 0, 2, 1, 1), 1002568822870835568480008273920),
  ((1, 0, 2, 2, 0), 352277870952557997653114224640),
  ((1, 0, 3, 0, 1), 261103726225427930063914926080),
  ((1, 0, 3, 1, 0), 125943789805618103699321651200),
  ((1, 0, 4, 0, 0), -2304036653547930666317905920),
  ((1, 1, 0, 0, 3), 381483972987908898523782840320),
  ((1, 1, 0, 1, 2), 1070608735663075526137662668800),
  ((1, 1, 0, 2, 1), 1119494778314198039049399173120),
  ((1, 1, 0, 3, 0), 352906540930489351451873116160),
  ((1, 1, 1, 0, 2), 996765552362424356703976816640),
  ((1, 1, 1, 1, 1), 1988914682630104483551426641920),
  ((1, 1, 1, 2, 0), 853960057000743387321933496320),
  ((1, 1, 2, 0, 1), 992149130267680126847449825280),
  ((1, 1, 2, 1, 0), 743401842068708160713670000640),
  ((1, 1, 3, 0, 0), 164884851289912064859963392000),
  ((1, 2, 0, 0, 2), 833423154217075760900614389760),
  ((1, 2, 0, 1, 1), 1839396499189438181912965283840),
  ((1, 2, 0, 2, 0), 910317250362901157809592729600),
  ((1, 2, 1, 0, 1), 2011946689944724842024701788160),
  ((1, 2, 1, 1, 0), 1884603564172162982770921963520),
  ((1, 2, 2, 0, 0), 878630219199800561758571069440),
  ((1, 3, 0, 0, 1), 1115089791218862239961149603840),
  ((1, 3, 0, 1, 0), 1101982549040821312156556328960),
  ((1, 3, 1, 0, 0), 1088875306862780384351963054080),
  ((1, 4, 0, 0, 0), 399115762356344015067734343680),
  ((2, 0, 0, 0, 3), 190741986493954449261891420160),
  ((2, 0, 0, 1, 2), 535304367831537763068831334400),
  ((2, 0, 0, 2, 1), 559747389157099019524699586560),
  ((2, 0, 0, 3, 0), 176453270465244675725936558080),
  ((2, 0, 1, 0, 2), 498382776181212178351988408320),
  ((2, 0, 1, 1, 1), 994457341315052241775713320960),
  ((2, 0, 1, 2, 0), 426980028500371693660966748160),
  ((2, 0, 2, 0, 1), 496074565133840063423724912640),
  ((2, 0, 2, 1, 0), 371700921034354080356835000320),
  ((2, 0, 3, 0, 0), 82442425644956032429981696000),
  ((2, 1, 0, 0, 2), 780492147161626172510227660800),
  ((2, 1, 0, 1, 1), 1751933349818905423052191825920),
  ((2, 1, 0, 2, 0), 874418705777879012619206000640),
  ((2, 1, 1, 0, 1), 1942882405314558501083928330240),
  ((2, 1, 1, 1, 0), 1830979263659139948070148505600),
  ((2, 1, 2, 0, 0), 859538061001860697528184340480),
  ((2, 2, 0, 0, 1), 1710619221301806696240963911680),
  ((2, 2, 0, 1, 0), 1706074076244209214934073999360),
  ((2, 2, 1, 0, 0), 1701528931186611733627184087040),
  ((2, 3, 0, 0, 0), 864069094919171669237033861120),
  ((3, 0, 0, 0, 2), 260164049053875390836742553600),
  ((3, 0, 0, 1, 1), 583977783272968474350730608640),
  ((3, 0, 0, 2, 0), 291472901925959670873068666880),
  ((3, 0, 1, 0, 1), 647627468438186167027976110080),
  ((3, 0, 1, 1, 0), 610326421219713316023382835200),
  ((3, 0, 2, 0, 0), 286512687000620232509394780160),
  ((3, 1, 0, 0, 1), 1153074325692375576260389109760),
  ((3, 1, 0, 1, 0), 1155082801723798558855795834880),
  ((3, 1, 1, 0, 0), 1157091277755221541451202560000),
  ((3, 2, 0, 0, 0), 911712924264520255489420820480),
  ((4, 0, 0, 0, 1), 288268581423093894065097277440),
  ((4, 0, 0, 1, 0), 288770700430949639713948958720),
  ((4, 0, 1, 0, 0), 289272819438805385362800640000),
  ((4, 1, 0, 0, 0), 467767419468597274307807150080),
  ((5, 0, 0, 0, 0), 93553483893719454861561430016)
]


private theorem polynomial12_degree : ∀ t ∈ polynomial12, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial13 : Polynomial := [
  ((0, 0, 0, 0, 5), 4723264491700986870535800487936),
  ((0, 0, 0, 1, 4), 19569776488812060167364663050240),
  ((0, 0, 0, 2, 3), 33097602927801361186603390730240),
  ((0, 0, 0, 3, 2), 29012911431208716256930399518720),
  ((0, 0, 0, 4, 1), 13348213950667985273723163770880),
  ((0, 0, 0, 5, 0), 2487162961079366209617283514368),
  ((0, 0, 1, 0, 4), 12020361286448260157882320814080),
  ((0, 0, 1, 1, 3), 39306236250322684580397412515840),
  ((0, 0, 1, 2, 2), 50388551875603144896937145139200),
  ((0, 0, 1, 3, 1), 30593496915023807783363286138880),
  ((0, 0, 1, 4, 0), 6946141310541855184524075335680),
  ((0, 0, 2, 0, 3), 12135592334164265717474651013120),
  ((0, 0, 2, 1, 2), 30524306139106092581644979404800),
  ((0, 0, 2, 2, 1), 27625074437865382626312763473920),
  ((0, 0, 2, 3, 0), 7986254321103272588004095426560),
  ((0, 0, 3, 0, 2), 7845611262727824012999277936640),
  ((0, 0, 3, 1, 1), 14296102496879804509750411919360),
  ((0, 0, 3, 2, 0), 5887831150600688587601713561600),
  ((0, 0, 4, 0, 1), 3970148444416481676025218990080),
  ((0, 0, 4, 1, 0), 3218505297465044048148472791040),
  ((0, 0, 5, 0, 0), 754793882127097355174366150656),
  ((0, 1, 0, 0, 4), 8517492053777334333714317967360),
  ((0, 1, 0, 1, 3), 27336999605788262338445401128960),
  ((0, 1, 0, 2, 2), 34946490540525555822009128058880),
  ((0, 1, 0, 3, 1), 21617869001461151014691274752000),
  ((0, 1, 0, 4, 0), 4945893112755421525476072488960),
  ((0, 1, 1, 0, 3), 18011341981804734340633062277120),
  ((0, 1, 1, 1, 2), 46821869794992407463701239562240),
  ((0, 1, 1, 2, 1), 44576360042159378188556807700480),
  ((0, 1, 1, 3, 0), 13275996114376879384091951104000),
  ((0, 1, 2, 0, 2), 22431832300647556067129661849600),
  ((0, 1, 2, 1, 1), 43858179048494833000554891837440),
  ((0, 1, 2, 2, 0), 19284602737827338470616968724480),
  ((0, 1, 3, 0, 1), 18860205087027892414699483955200),
  ((0, 1, 3, 1, 0), 16515577867157126422872499159040),
  ((0, 1, 4, 0, 0), 5081076670757367131471934914560),
  ((0, 2, 0, 0, 3), 7709326483571140669616297082880),
  ((0, 2, 0, 1, 2), 21594234811118918183029917614080),
  ((0, 2, 0, 2, 1), 22071024733769535940977701683200),
  ((0, 2, 0, 3, 0), 6946072396009346372785741496320),
  ((0, 2, 1, 0, 2), 25058807779009806181507677552640),
  ((0, 2, 1, 1, 1), 51952210848972178049790923243520),
  ((0, 2, 1, 2, 0), 24323294486470438074914984427520),
  ((0, 2, 2, 0, 1), 35154268513236400310673221877760),
  ((0, 2, 2, 1, 0), 32491447876198506257972744683520),
  ((0, 2, 3, 0, 0), 13238831359386288310364982476800),
  ((0, 3, 0, 0, 2), 10019041795498399335268137041920),
  ((0, 3, 0, 1, 1), 21486109844592039462768130129920),
  ((0, 3, 0, 2, 0), 10475886288351418114030572666880),
  ((0, 3, 1, 0, 1), 28943422637673619168708798709760),
  ((0, 3, 1, 1, 0), 27647684562665813694001813913600),
  ((0, 3, 2, 0, 0), 16534786972385705885639209123840),
  ((0, 4, 0, 0, 1), 8738177294289989520604402810880),
  ((0, 4, 0, 1, 0), 8512236507471016041207656611840),
  ((0, 4, 1, 0, 0), 9946800350471203830815501844480),
  ((0, 5, 0, 0, 0), 2321460996058073019964018655232),
  ((1, 0, 0, 0, 4), 8517492053777334333714317967360),
  ((1, 0, 0, 1, 3), 27336999605788262338445401128960),
  ((1, 0, 0, 2, 2), 34946490540525555822009128058880),
  ((1, 0, 0, 3, 1), 21617869001461151014691274752000),
  ((1, 0, 0, 4, 0), 4945893112755421525476072488960),
  ((1, 0, 1, 0, 3), 16405759066040136047397290639360),
  ((1, 0, 1, 1, 2), 42357374754482697698873924648960),
  ((1, 0, 1, 2, 1), 40417251761417010872369492787200),
  ((1, 0, 1, 3, 0), 11976428373255362634536179466240),
  ((1, 0, 2, 0, 2), 19528815520897550327909816729600),
  ((1, 0, 2, 1, 1), 38647040037523025871555201597440),
  ((1, 0, 2, 2, 0), 16932441426529620342277123604480),
  ((1, 0, 3, 0, 1), 17521157350626780555588864573440),
  ((1, 0, 3, 1, 0), 15423726980349242237361879777280),
  ((1, 0, 4, 0, 0), 5058404206110578190743827906560),
  ((1, 1, 0, 0, 3), 12207487135613084752761050890240),
  ((1, 1, 0, 1, 2), 34259479541218416836405205401600),
  ((1, 1, 0, 2, 1), 35823832906054337249580773539840),
  ((1, 1, 0, 3, 0), 11293009309775659246459939717120),
  ((1, 1, 1, 0, 2), 42617789772745214056083289538560),
  ((1, 1, 1, 1, 1), 90683322896143693558037715353600),
  ((1, 1, 1, 2, 0), 42793512923624731247057903288320),
  ((1, 1, 2, 0, 1), 66890495070509732246242417704960),
  ((1, 1, 2, 1, 0), 62548452940283984501801463316480),
  ((1, 1, 3, 0, 0), 27140937038812921606815728271360),
  ((1, 2, 0, 0, 2), 26669540934946424348819660472320),
  ((1, 2, 0, 1, 1), 58860687974062021821214889082880),
  ((1, 2, 0, 2, 0), 29130152011612837049906967347200),
  ((1, 2, 1, 0, 1), 85715457017620984990530409594880),
  ((1, 2, 1, 1, 0), 83048819380714030707849455206400),
  ((1, 2, 2, 0, 0), 52319605711409646441766930350080),
  ((1, 3, 0, 0, 1), 35682873319003591678756787322880),
  ((1, 3, 0, 1, 0), 35263441569306281989009802526720),
  ((1, 3, 1, 0, 0), 42965413700610503113966406860800),
  ((1, 4, 0, 0, 0), 12771704395403008482167498997760),
  ((2, 0, 0, 0, 3), 6103743567806542376380525445120),
  ((2, 0, 0, 1, 2), 17129739770609208418202602700800),
  ((2, 0, 0, 2, 1), 17911916453027168624790386769920),
  ((2, 0, 0, 3, 0), 5646504654887829623229969858560),
  ((2, 0, 1, 0, 2), 20461998773485413613795457105920),
  ((2, 0, 1, 1, 1), 43942251058143322637246482350080),
  ((2, 0, 1, 2, 0), 20822379748452011300482763980800),
  ((2, 0, 2, 0, 1), 33196609534001642085988937236480),
  ((2, 0, 2, 1, 0), 31270034087501625946888460042240),
  ((2, 0, 3, 0, 0), 14030314051010400531289535938560),
  ((2, 1, 0, 0, 2), 24975748709172037520327285145600),
  ((2, 1, 0, 1, 1), 56061867194204973537670138429440),
  ((2, 1, 0, 2, 0), 27981398584892128403814592020480),
  ((2, 1, 1, 0, 1), 85825933566690750297053698457600),
  ((2, 1, 1, 1, 0), 83890038658360934047012744069120),
  ((2, 1, 2, 0, 0), 54838425665060793379949232783360),
  ((2, 2, 0, 0, 1), 54739815081657814279710845173760),
  ((2, 2, 0, 1, 0), 54594370439814694877890367979520),
  ((2, 2, 1, 0, 0), 68699779455106027861412570726400),
  ((2, 3, 0, 0, 0), 27650211037413493415585083555840),
  ((3, 0, 0, 0, 2), 8325249569724012506775761715200),
  ((3, 0, 0, 1, 1), 18687289064734991179223379476480),
  ((3, 0, 0, 2, 0), 9327132861630709467938197340160),
  ((3, 0, 1, 0, 1), 28811228706088987892613843517440),
  ((3, 0, 1, 1, 0), 28246547567096189998066858721280),
  ((3, 0, 2, 0, 0), 18842535112162896235600145285120),
  ((3, 1, 0, 0, 1), 36898378422156018440332451512320),
  ((3, 1, 0, 1, 0), 36962649655161553883385466716160),
  ((3, 1, 1, 0, 0), 47688274020548192838880707215360),
  ((3, 2, 0, 0, 0), 29174813576464648175661466255360),
  ((4, 0, 0, 0, 1), 9224594605539004610083112878080),
  ((4, 0, 0, 1, 0), 9240662413790388470846366679040),
  ((4, 0, 1, 0, 0), 12112643822518442554729724641280),
  ((4, 1, 0, 0, 0), 14968557422995112777849828802560),
  ((5, 0, 0, 0, 0), 2993711484599022555569965760512)
]


private theorem polynomial13_degree : ∀ t ∈ polynomial13, degree t.1 = 5 := by decide +kernel

private theorem polynomial13_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial13 x :=
  eval_nonnegative polynomial13 (by decide +kernel) x hx


private noncomputable def polynomial14 : Polynomial := [
  ((0, 0, 0, 0, 5), 4723264491700986870535800487936),
  ((0, 0, 0, 1, 4), 19569776488812060167364663050240),
  ((0, 0, 0, 2, 3), 33097602927801361186603390730240),
  ((0, 0, 0, 3, 2), 29012911431208716256930399518720),
  ((0, 0, 0, 4, 1), 13348213950667985273723163770880),
  ((0, 0, 0, 5, 0), 2487162961079366209617283514368),
  ((0, 0, 1, 0, 4), 15523230519119185982050323660800),
  ((0, 0, 1, 1, 3), 51275472894857106822349423902720),
  ((0, 0, 1, 2, 2), 65830613210680733971865162219520),
  ((0, 0, 1, 3, 1), 39569124828586464552035297525760),
  ((0, 0, 1, 4, 0), 8946389508328288843572078182400),
  ((0, 0, 2, 0, 3), 20229011856618734858248776581120),
  ((0, 0, 2, 1, 2), 50047719777558473582207356108800),
  ((0, 0, 2, 2, 1), 43418602400912310069115140177920),
  ((0, 0, 2, 3, 0), 12339097451668677956618220994560),
  ((0, 0, 3, 0, 2), 13136134661753580863222794158080),
  ((0, 0, 3, 1, 1), 21354415634411420712597444362240),
  ((0, 0, 3, 2, 0), 8134940938085612854145229783040),
  ((0, 0, 4, 0, 1), 4109140486328919924687325102080),
  ((0, 0, 4, 1, 0), 2554120709117107072490578903040),
  ((0, 0, 5, 0, 0), 199820186381058844058766540800),
  ((0, 1, 0, 0, 4), 12020361286448260157882320814080),
  ((0, 1, 0, 1, 3), 39306236250322684580397412515840),
  ((0, 1, 0, 2, 2), 50388551875603144896937145139200),
  ((0, 1, 0, 3, 1), 30593496915023807783363286138880),
  ((0, 1, 0, 4, 0), 6946141310541855184524075335680),
  ((0, 1, 1, 0, 3), 30531027354852328529265541775360),
  ((0, 1, 1, 1, 2), 75275354761431962862878678056960),
  ((0, 1, 1, 2, 1), 65923937709302152316694246195200),
  ((0, 1, 1, 3, 0), 18669021170036210967924430602240),
  ((0, 1, 2, 0, 2), 29478813729153470068980365393920),
  ((0, 1, 2, 1, 1), 48072724617550500164576298926080),
  ((0, 1, 2, 2, 0), 17838857342369347243667672268800),
  ((0, 1, 3, 0, 1), 12395940592264686730397289021440),
  ((0, 1, 3, 1, 0), 7123342055124103804170304225280),
  ((0, 1, 4, 0, 0), 462685879495880219485829857280),
  ((0, 2, 0, 0, 3), 12135592334164265717474651013120),
  ((0, 2, 0, 1, 2), 30524306139106092581644979404800),
  ((0, 2, 0, 2, 1), 27625074437865382626312763473920),
  ((0, 2, 0, 3, 0), 7986254321103272588004095426560),
  ((0, 2, 1, 0, 2), 24641835275719388010866005770240),
  ((0, 2, 1, 1, 1), 41918435932783994057947579678720),
  ((0, 2, 1, 2, 0), 16042384165776793054993312645120),
  ((0, 2, 2, 0, 1), 17276600657064606047081573908480),
  ((0, 2, 2, 1, 0), 10642107812416804876301096714240),
  ((0, 2, 3, 0, 0), 1335871655923001235173539840000),
  ((0, 3, 0, 0, 2), 7845611262727824012999277936640),
  ((0, 3, 0, 1, 1), 14296102496879804509750411919360),
  ((0, 3, 0, 2, 0), 5887831150600688587601713561600),
  ((0, 3, 1, 0, 1), 12900982468303960993502267965440),
  ((0, 3, 1, 1, 0), 9232464512563225962315283169280),
  ((0, 3, 2, 0, 0), 2781973278411245465564149186560),
  ((0, 4, 0, 0, 1), 3970148444416481676025218990080),
  ((0, 4, 0, 1, 0), 3218505297465044048148472791040),
  ((0, 4, 1, 0, 0), 2466862150513606420271726592000),
  ((0, 5, 0, 0, 0), 754793882127097355174366150656),
  ((1, 0, 0, 0, 4), 8517492053777334333714317967360),
  ((1, 0, 0, 1, 3), 27336999605788262338445401128960),
  ((1, 0, 0, 2, 2), 34946490540525555822009128058880),
  ((1, 0, 0, 3, 1), 21617869001461151014691274752000),
  ((1, 0, 0, 4, 0), 4945893112755421525476072488960),
  ((1, 0, 1, 0, 3), 20604030996467187342033530388480),
  ((1, 0, 1, 1, 2), 50455269967746978561342643896320),
  ((1, 0, 1, 2, 1), 45010670616779684495158212034560),
  ((1, 0, 1, 3, 0), 12659847436735066022612419215360),
  ((1, 0, 2, 0, 2), 19549223473046197548292348313600),
  ((1, 0, 2, 1, 1), 32082202331866738191360264765440),
  ((1, 0, 2, 2, 0), 11272891870481855924899655188480),
  ((1, 0, 3, 0, 1), 8355319239213693762045277634560),
  ((1, 0, 3, 1, 0), 4030201273779779318378292838400),
  ((1, 0, 4, 0, 0), -73729172913533781322172989440),
  ((1, 1, 0, 0, 3), 16405759066040136047397290639360),
  ((1, 1, 0, 1, 2), 42357374754482697698873924648960),
  ((1, 1, 0, 2, 1), 40417251761417010872369492787200),
  ((1, 1, 0, 3, 0), 11976428373255362634536179466240),
  ((1, 1, 1, 0, 2), 35497472310844987255555977379840),
  ((1, 1, 1, 1, 1), 63904837253948409928183091036160),
  ((1, 1, 1, 2, 0), 24936252782493750122050591129600),
  ((1, 1, 2, 0, 1), 28407364943103422672627113656320),
  ((1, 1, 2, 1, 0), 17939731383768999548986159267840),
  ((1, 1, 3, 0, 0), 2490699274811525475115068293120),
  ((1, 2, 0, 0, 2), 19528815520897550327909816729600),
  ((1, 2, 0, 1, 1), 38647040037523025871555201597440),
  ((1, 2, 0, 2, 0), 16932441426529620342277123604480),
  ((1, 2, 1, 0, 1), 38236449033250951087290769735680),
  ((1, 2, 1, 1, 0), 29993908941811468922369815347200),
  ((1, 2, 2, 0, 0), 10875684425185993378724430479360),
  ((1, 3, 0, 0, 1), 17521157350626780555588864573440),
  ((1, 3, 0, 1, 0), 15423726980349242237361879777280),
  ((1, 3, 1, 0, 0), 13326296610071703919134894981120),
  ((1, 4, 0, 0, 0), 5058404206110578190743827906560),
  ((2, 0, 0, 0, 3), 6103743567806542376380525445120),
  ((2, 0, 0, 1, 2), 17129739770609208418202602700800),
  ((2, 0, 0, 2, 1), 17911916453027168624790386769920),
  ((2, 0, 0, 3, 0), 5646504654887829623229969858560),
  ((2, 0, 1, 0, 2), 15948248837798789707263629066240),
  ((2, 0, 1, 1, 1), 31822634922081671736822826270720),
  ((2, 0, 1, 2, 0), 13663360912011894197150935941120),
  ((2, 0, 2, 0, 1), 15874386084282882029559197204480),
  ((2, 0, 2, 1, 0), 11894429473099330571418720010240),
  ((2, 0, 3, 0, 0), 2638157620638593037759414272000),
  ((2, 1, 0, 0, 2), 20461998773485413613795457105920),
  ((2, 1, 0, 1, 1), 43942251058143322637246482350080),
  ((2, 1, 0, 2, 0), 20822379748452011300482763980800),
  ((2, 1, 1, 0, 1), 46960504569315818046902050488320),
  ((2, 1, 1, 1, 0), 41190097691645569740541096099840),
  ((2, 1, 2, 0, 0), 17709845406987660717090070855680),
  ((2, 2, 0, 0, 1), 33196609534001642085988937236480),
  ((2, 2, 0, 1, 0), 31270034087501625946888460042240),
  ((2, 2, 1, 0, 0), 29343458641001609807787982848000),
  ((2, 3, 0, 0, 0), 14030314051010400531289535938560),
  ((3, 0, 0, 0, 2), 8325249569724012506775761715200),
  ((3, 0, 0, 1, 1), 18687289064734991179223379476480),
  ((3, 0, 0, 2, 0), 9327132861630709467938197340160),
  ((3, 0, 1, 0, 1), 20724078990021957344895235522560),
  ((3, 0, 1, 1, 0), 19530445479030826112748250726400),
  ((3, 0, 2, 0, 0), 9168405984019847440300632965120),
  ((3, 1, 0, 0, 1), 28811228706088987892613843517440),
  ((3, 1, 0, 1, 0), 28246547567096189998066858721280),
  ((3, 1, 1, 0, 0), 27681866428103392103519873925120),
  ((3, 2, 0, 0, 0), 18842535112162896235600145285120),
  ((4, 0, 0, 0, 1), 9224594605539004610083112878080),
  ((4, 0, 0, 1, 0), 9240662413790388470846366679040),
  ((4, 0, 1, 0, 0), 9256730222041772331609620480000),
  ((4, 1, 0, 0, 0), 12112643822518442554729724641280),
  ((5, 0, 0, 0, 0), 2993711484599022555569965760512)
]


private theorem polynomial14_degree : ∀ t ∈ polynomial14, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial15 : Polynomial := [
  ((0, 0, 0, 0, 5), 151144463734431579857145615613952),
  ((0, 0, 0, 1, 4), 626232847641985925355669217607680),
  ((0, 0, 0, 2, 3), 1059123293689643557971308503367680),
  ((0, 0, 0, 3, 2), 928413165798678920221772784599040),
  ((0, 0, 0, 4, 1), 427142846421375528759141240668160),
  ((0, 0, 0, 5, 0), 79589214754539718707753072459776),
  ((0, 0, 1, 0, 4), 384651561166344325052234266050560),
  ((0, 0, 1, 1, 3), 1257799560010325906572717200506880),
  ((0, 0, 1, 2, 2), 1612433660019300636701988644454400),
  ((0, 0, 1, 3, 1), 978991901280761849067625156444160),
  ((0, 0, 1, 4, 0), 222276521937339365904770410741760),
  ((0, 0, 2, 0, 3), 375494291367139716613302659317760),
  ((0, 0, 2, 1, 2), 941061836127317284494020821647360),
  ((0, 0, 2, 2, 1), 850729515765753305512509911859200),
  ((0, 0, 2, 3, 0), 245163596346332588819684880547840),
  ((0, 0, 3, 0, 2), 227835426169290322502218133012480),
  ((0, 0, 3, 1, 1), 415786167812379287280015659499520),
  ((0, 0, 3, 2, 0), 169593306328840289776536073011200),
  ((0, 0, 4, 0, 1), 116575038810772915342540296683520),
  ((0, 0, 4, 1, 0), 94499718697634863091764418314240),
  ((0, 0, 5, 0, 0), 24183096324766760427976227028992),
  ((0, 1, 0, 0, 4), 384651561166344325052234266050560),
  ((0, 1, 0, 1, 3), 1257799560010325906572717200506880),
  ((0, 1, 0, 2, 2), 1612433660019300636701988644454400),
  ((0, 1, 0, 3, 1), 978991901280761849067625156444160),
  ((0, 1, 0, 4, 0), 222276521937339365904770410741760),
  ((0, 1, 1, 0, 3), 750988582734279433226605318635520),
  ((0, 1, 1, 1, 2), 1882123672254634568988041643294720),
  ((0, 1, 1, 2, 1), 1701459031531506611025019823718400),
  ((0, 1, 1, 3, 0), 490327192692665177639369761095680),
  ((0, 1, 2, 0, 2), 683506278507870967506654399037440),
  ((0, 1, 2, 1, 1), 1247358503437137861840046978498560),
  ((0, 1, 2, 2, 0), 508779918986520869329608219033600),
  ((0, 1, 3, 0, 1), 466300155243091661370161186734080),
  ((0, 1, 3, 1, 0), 377998874790539452367057673256960),
  ((0, 1, 4, 0, 0), 120915481623833802139881135144960),
  ((0, 2, 0, 0, 3), 388338954693256502959188832419840),
  ((0, 2, 0, 1, 2), 976777796451394962612639340953600),
  ((0, 2, 0, 2, 1), 884002382011692244042008431165440),
  ((0, 2, 0, 3, 0), 255560138275304722816131053649920),
  ((0, 2, 1, 0, 2), 706730412745871013420413159997440),
  ((0, 2, 1, 1, 1), 1289047615524912318872044500418560),
  ((0, 2, 1, 2, 0), 527597209476902614356326979993600),
  ((0, 2, 2, 0, 1), 709677273794537593762890247045120),
  ((0, 2, 2, 1, 0), 575248406733839197964474976829440),
  ((0, 2, 3, 0, 0), 241590199337094002629144393809920),
  ((0, 3, 0, 0, 2), 251059560407290368415976893972480),
  ((0, 3, 0, 1, 1), 457475279900153744312013181419520),
  ((0, 3, 0, 2, 0), 188410596819222034803254833971200),
  ((0, 3, 1, 0, 1), 486754237102891864785458120622080),
  ((0, 3, 1, 1, 0), 394499063886599491194834607144960),
  ((0, 3, 2, 0, 0), 241108671515946799327908640849920),
  ((0, 4, 0, 0, 1), 127044750221327413632807007682560),
  ((0, 4, 0, 1, 0), 102992169518881409540751129313280),
  ((0, 4, 1, 0, 0), 120404261705986953776248871976960),
  ((0, 5, 0, 0, 0), 24153404228067115365579716820992),
  ((1, 0, 0, 0, 4), 272559745720874698678858174955520),
  ((1, 0, 0, 1, 3), 874783987385224394830252836126720),
  ((1, 0, 0, 2, 2), 1118287697296817786304292097884160),
  ((1, 0, 0, 3, 1), 691771808046756832470120792064000),
  ((1, 0, 0, 4, 0), 158268579608173488815234319646720),
  ((1, 0, 1, 0, 3), 524984290113284353516713300459520),
  ((1, 0, 1, 1, 2), 1355435992143446326363965588766720),
  ((1, 0, 1, 2, 1), 1293352056365344347915823769190400),
  ((1, 0, 1, 3, 0), 383245707944171604305157742919680),
  ((1, 0, 2, 0, 2), 611371758862526515865175132733440),
  ((1, 0, 2, 1, 1), 1214314714961880441621408445890560),
  ((1, 0, 2, 2, 0), 532648098235182181784128952729600),
  ((1, 0, 3, 0, 1), 556698827200005393184727320494080),
  ((1, 0, 3, 1, 0), 493492185248929890731383807016960),
  ((1, 0, 4, 0, 0), 169406564663170793438773730344960),
  ((1, 1, 0, 0, 3), 524984290113284353516713300459520),
  ((1, 1, 0, 1, 2), 1355435992143446326363965588766720),
  ((1, 1, 0, 2, 1), 1293352056365344347915823769190400),
  ((1, 1, 0, 3, 0), 383245707944171604305157742919680),
  ((1, 1, 1, 0, 2), 1222743517725053031730350265466880),
  ((1, 1, 1, 1, 1), 2428629429923760883242816891781120),
  ((1, 1, 1, 2, 0), 1065296196470364363568257905459200),
  ((1, 1, 2, 0, 1), 1670096481600016179554181961482240),
  ((1, 1, 2, 1, 0), 1480476555746789672194151421050880),
  ((1, 1, 3, 0, 0), 677626258652683173755094921379840),
  ((1, 2, 0, 0, 2), 624922096668721610493114135347200),
  ((1, 2, 0, 1, 1), 1236705281200736827889766451118080),
  ((1, 2, 0, 2, 0), 541838125648947850952867955343360),
  ((1, 2, 1, 0, 1), 1674074689620067764148298307338240),
  ((1, 2, 1, 1, 0), 1480543633869035533058347766906880),
  ((1, 2, 2, 0, 0), 1008721656349423213608806656245760),
  ((1, 3, 0, 0, 1), 560677035220056977778843666350080),
  ((1, 3, 0, 1, 0), 493559263371175751595580152872960),
  ((1, 3, 1, 0, 0), 662190795393480079707423469731840),
  ((1, 4, 0, 0, 0), 161868934595538502103802493009920),
  ((2, 0, 0, 0, 3), 195319794169809356044176814243840),
  ((2, 0, 0, 1, 2), 548151672659494669382483286425600),
  ((2, 0, 0, 2, 1), 573181326496869395993292376637440),
  ((2, 0, 0, 3, 0), 180688148956410547943359035473920),
  ((2, 0, 1, 0, 2), 654783960751533235641454627389440),
  ((2, 0, 1, 1, 1), 1406152033860586324391887435202560),
  ((2, 0, 1, 2, 0), 666316151950464361615448447385600),
  ((2, 0, 2, 0, 1), 1067153525500662253797948648325120),
  ((2, 0, 2, 1, 0), 1007437923143473117877933378109440),
  ((2, 0, 3, 0, 0), 462483487003755979616074774609920),
  ((2, 1, 0, 0, 2), 654783960751533235641454627389440),
  ((2, 1, 0, 1, 1), 1406152033860586324391887435202560),
  ((2, 1, 0, 2, 0), 666316151950464361615448447385600),
  ((2, 1, 1, 0, 1), 2134307051001324507595897296650240),
  ((2, 1, 1, 1, 0), 2014875846286946235755866756218880),
  ((2, 1, 2, 0, 0), 1387450461011267938848224323829760),
  ((2, 2, 0, 0, 1), 1062291505088052546751645991567360),
  ((2, 2, 0, 1, 0), 1000641090800052030300430721351680),
  ((2, 2, 1, 0, 0), 1373937023639844776233414699253760),
  ((2, 3, 0, 0, 0), 448970049632332817001265150033920),
  ((3, 0, 0, 0, 2), 266407986231168400216824374886400),
  ((3, 0, 0, 1, 1), 597993250071519717735148143247360),
  ((3, 0, 0, 2, 0), 298468251572182702974022314885120),
  ((3, 0, 1, 0, 1), 921959318594847612563642992558080),
  ((3, 0, 1, 1, 0), 903889522147078079938139479080960),
  ((3, 0, 2, 0, 0), 609059533745417298579510179921920),
  ((3, 1, 0, 0, 1), 921959318594847612563642992558080),
  ((3, 1, 0, 1, 0), 903889522147078079938139479080960),
  ((3, 1, 1, 0, 0), 1218119067490834597159020359843840),
  ((3, 2, 0, 0, 0), 602961123589212679539204649123840),
  ((4, 0, 0, 0, 1), 295187027377248147522659612098560),
  ((4, 0, 0, 1, 0), 295701197241292431067083733729280),
  ((4, 0, 1, 0, 0), 387604602320590161751351188520960),
  ((4, 1, 0, 0, 0), 387604602320590161751351188520960),
  ((5, 0, 0, 0, 0), 95798767507168721778238904336384)
]


private theorem polynomial15_degree : ∀ t ∈ polynomial15, degree t.1 = 5 := by decide +kernel

private theorem polynomial15_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial15 x :=
  eval_nonnegative polynomial15 (by decide +kernel) x hx


private noncomputable def polynomial16 : Polynomial := [
  ((0, 0, 0, 0, 5), 151144463734431579857145615613952),
  ((0, 0, 0, 1, 4), 626232847641985925355669217607680),
  ((0, 0, 0, 2, 3), 1059123293689643557971308503367680),
  ((0, 0, 0, 3, 2), 928413165798678920221772784599040),
  ((0, 0, 0, 4, 1), 427142846421375528759141240668160),
  ((0, 0, 0, 5, 0), 79589214754539718707753072459776),
  ((0, 0, 1, 0, 4), 496743376611813951425610357145600),
  ((0, 0, 1, 1, 3), 1640815132635427418315181564887040),
  ((0, 0, 1, 2, 2), 2106579622741783487099685191024640),
  ((0, 0, 1, 3, 1), 1266211994514766865665129520824320),
  ((0, 0, 1, 4, 0), 286284464266505242994306501836800),
  ((0, 0, 2, 0, 3), 647328379411799515463960850595840),
  ((0, 0, 2, 1, 2), 1601527032881871154630635395481600),
  ((0, 0, 2, 2, 1), 1389395276829193922211684485693440),
  ((0, 0, 2, 3, 0), 394851118453397694611783071825920),
  ((0, 0, 3, 0, 2), 420356309176114587623129413058560),
  ((0, 0, 3, 1, 1), 683341300301165462803118219591680),
  ((0, 0, 3, 2, 0), 260318110018739611332647353057280),
  ((0, 0, 4, 0, 1), 131492495562525437589994403266560),
  ((0, 0, 4, 1, 0), 81731862691747426319698524897280),
  ((0, 0, 5, 0, 0), 6394245964193883009880529305600),
  ((0, 1, 0, 0, 4), 384651561166344325052234266050560),
  ((0, 1, 0, 1, 3), 1257799560010325906572717200506880),
  ((0, 1, 0, 2, 2), 1612433660019300636701988644454400),
  ((0, 1, 0, 3, 1), 978991901280761849067625156444160),
  ((0, 1, 0, 4, 0), 222276521937339365904770410741760),
  ((0, 1, 1, 0, 3), 976992875355274512936497336811520),
  ((0, 1, 1, 1, 2), 2408811352365822811612117697822720),
  ((0, 1, 1, 2, 1), 2109566006697668874134215878246400),
  ((0, 1, 1, 3, 0), 597408677441158750973581779271680),
  ((0, 1, 2, 0, 2), 943322039332911042207371692605440),
  ((0, 1, 2, 1, 1), 1538327187761616005266441565634560),
  ((0, 1, 2, 2, 0), 570843434955819111797365512601600),
  ((0, 1, 3, 0, 1), 396670098952469975372713248686080),
  ((0, 1, 3, 1, 0), 227946945763971321733449735208960),
  ((0, 1, 4, 0, 0), 14805948143868167023546555432960),
  ((0, 2, 0, 0, 3), 388338954693256502959188832419840),
  ((0, 2, 0, 1, 2), 976777796451394962612639340953600),
  ((0, 2, 0, 2, 1), 884002382011692244042008431165440),
  ((0, 2, 0, 3, 0), 255560138275304722816131053649920),
  ((0, 2, 1, 0, 2), 788538728823020416347712184647680),
  ((0, 2, 1, 1, 1), 1341389949849087809854322549719040),
  ((0, 2, 1, 2, 0), 513356293304857377759786004643840),
  ((0, 2, 2, 0, 1), 552851221026067393506610365071360),
  ((0, 2, 2, 1, 0), 340547449997337756041635094855680),
  ((0, 2, 3, 0, 0), 42747892989536039525553274880000),
  ((0, 3, 0, 0, 2), 251059560407290368415976893972480),
  ((0, 3, 0, 1, 1), 457475279900153744312013181419520),
  ((0, 3, 0, 2, 0), 188410596819222034803254833971200),
  ((0, 3, 1, 0, 1), 412831438985726751792072574894080),
  ((0, 3, 1, 1, 0), 295438864402023230794089061416960),
  ((0, 3, 2, 0, 0), 89023144909159854898052773969920),
  ((0, 4, 0, 0, 1), 127044750221327413632807007682560),
  ((0, 4, 0, 1, 0), 102992169518881409540751129313280),
  ((0, 4, 1, 0, 0), 78939588816435405448695250944000),
  ((0, 5, 0, 0, 0), 24153404228067115365579716820992),
  ((1, 0, 0, 0, 4), 384651561166344325052234266050560),
  ((1, 0, 0, 1, 3), 1257799560010325906572717200506880),
  ((1, 0, 0, 2, 2), 1612433660019300636701988644454400),
  ((1, 0, 0, 3, 1), 978991901280761849067625156444160),
  ((1, 0, 0, 4, 0), 222276521937339365904770410741760),
  ((1, 0, 1, 0, 3), 976992875355274512936497336811520),
  ((1, 0, 1, 1, 2), 2408811352365822811612117697822720),
  ((1, 0, 1, 2, 1), 2109566006697668874134215878246400),
  ((1, 0, 1, 3, 0), 597408677441158750973581779271680),
  ((1, 0, 2, 0, 2), 943322039332911042207371692605440),
  ((1, 0, 2, 1, 1), 1538327187761616005266441565634560),
  ((1, 0, 2, 2, 0), 570843434955819111797365512601600),
  ((1, 0, 3, 0, 1), 396670098952469975372713248686080),
  ((1, 0, 3, 1, 0), 227946945763971321733449735208960),
  ((1, 0, 4, 0, 0), 14805948143868167023546555432960),
  ((1, 1, 0, 0, 3), 750988582734279433226605318635520),
  ((1, 1, 0, 1, 2), 1882123672254634568988041643294720),
  ((1, 1, 0, 2, 1), 1701459031531506611025019823718400),
  ((1, 1, 0, 3, 0), 490327192692665177639369761095680),
  ((1, 1, 1, 0, 2), 1511281596306430838296267330682880),
  ((1, 1, 1, 1, 1), 2560804583824790564117371022213120),
  ((1, 1, 1, 2, 0), 969823479475719113750174970675200),
  ((1, 1, 2, 0, 1), 1049522987518359725821103691530240),
  ((1, 1, 2, 1, 0), 628956120786260975383953151098880),
  ((1, 1, 3, 0, 0), 69463084684720741648934203555840),
  ((1, 2, 0, 0, 2), 706730412745871013420413159997440),
  ((1, 2, 0, 1, 1), 1289047615524912318872044500418560),
  ((1, 2, 0, 2, 0), 527597209476902614356326979993600),
  ((1, 2, 1, 0, 1), 1164634405558082610903262680842240),
  ((1, 2, 1, 1, 0), 820449993066321258799552140410880),
  ((1, 2, 2, 0, 0), 238132790287279953347920799989760),
  ((1, 3, 0, 0, 1), 486754237102891864785458120622080),
  ((1, 3, 0, 1, 0), 394499063886599491194834607144960),
  ((1, 3, 1, 0, 0), 302243890670307117604211093667840),
  ((1, 4, 0, 0, 0), 120404261705986953776248871976960),
  ((2, 0, 0, 0, 3), 375494291367139716613302659317760),
  ((2, 0, 0, 1, 2), 941061836127317284494020821647360),
  ((2, 0, 0, 2, 1), 850729515765753305512509911859200),
  ((2, 0, 0, 3, 0), 245163596346332588819684880547840),
  ((2, 0, 1, 0, 2), 755640798153215419148133665341440),
  ((2, 0, 1, 1, 1), 1280402291912395282058685511106560),
  ((2, 0, 1, 2, 0), 484911739737859556875087485337600),
  ((2, 0, 2, 0, 1), 524761493759179862910551845765120),
  ((2, 0, 2, 1, 0), 314478060393130487691976575549440),
  ((2, 0, 3, 0, 0), 34731542342360370824467101777920),
  ((2, 1, 0, 0, 2), 683506278507870967506654399037440),
  ((2, 1, 0, 1, 1), 1247358503437137861840046978498560),
  ((2, 1, 0, 2, 0), 508779918986520869329608219033600),
  ((2, 1, 1, 0, 1), 1127704449858533788666785158922240),
  ((2, 1, 1, 1, 0), 787516692996447042008194618490880),
  ((2, 1, 2, 0, 0), 223664468067180147674802039029760),
  ((2, 2, 0, 0, 1), 709677273794537593762890247045120),
  ((2, 2, 0, 1, 0), 575248406733839197964474976829440),
  ((2, 2, 1, 0, 0), 440819539673140802166059706613760),
  ((2, 3, 0, 0, 0), 241108671515946799327908640849920),
  ((3, 0, 0, 0, 2), 227835426169290322502218133012480),
  ((3, 0, 0, 1, 1), 415786167812379287280015659499520),
  ((3, 0, 0, 2, 0), 169593306328840289776536073011200),
  ((3, 0, 1, 0, 1), 375901483286177929555595052974080),
  ((3, 0, 1, 1, 0), 262505564332149014002731539496960),
  ((3, 0, 2, 0, 0), 74554822689060049224934013009920),
  ((3, 1, 0, 0, 1), 466300155243091661370161186734080),
  ((3, 1, 0, 1, 0), 377998874790539452367057673256960),
  ((3, 1, 1, 0, 0), 289697594337987243363954159779840),
  ((3, 2, 0, 0, 0), 241590199337094002629144393809920),
  ((4, 0, 0, 0, 1), 116575038810772915342540296683520),
  ((4, 0, 0, 1, 0), 94499718697634863091764418314240),
  ((4, 0, 1, 0, 0), 72424398584496810840988539944960),
  ((4, 1, 0, 0, 0), 120915481623833802139881135144960),
  ((5, 0, 0, 0, 0), 24183096324766760427976227028992)
]


private theorem polynomial16_degree : ∀ t ∈ polynomial16, degree t.1 = 5 := by decide +kernel

private theorem polynomial16_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial16 x :=
  eval_nonnegative polynomial16 (by decide +kernel) x hx


private theorem polynomial14_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial14) x = eval polynomial15 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial14) polynomial15
    (splitRaw_homogeneous polynomial14 0 2 (by decide) polynomial14_degree)
    polynomial15_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial14_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial14) x = eval polynomial16 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial14) polynomial16
    (splitRaw_homogeneous polynomial14 2 0 (by decide) polynomial14_degree)
    polynomial16_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial14_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial14 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial14
    (summed_exponents_le_five polynomial14_degree (by decide))
    (summed_exponents_le_five polynomial14_degree (by decide))
    (fun z hz => (polynomial14_split_0_2 z).symm ▸ polynomial15_nonnegative z hz)
    (fun z hz => (polynomial14_split_2_0 z).symm ▸ polynomial16_nonnegative z hz) x hx


private theorem polynomial12_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial12) x = eval polynomial13 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial12) polynomial13
    (splitRaw_homogeneous polynomial12 1 2 (by decide) polynomial12_degree)
    polynomial13_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial12_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial12) x = eval polynomial14 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial12) polynomial14
    (splitRaw_homogeneous polynomial12 2 1 (by decide) polynomial12_degree)
    polynomial14_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial12_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial12 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial12
    (summed_exponents_le_five polynomial12_degree (by decide))
    (summed_exponents_le_five polynomial12_degree (by decide))
    (fun z hz => (polynomial12_split_1_2 z).symm ▸ polynomial13_nonnegative z hz)
    (fun z hz => (polynomial12_split_2_1 z).symm ▸ polynomial14_nonnegative z hz) x hx


private theorem polynomial10_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial10) x = eval polynomial11 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial10) polynomial11
    (splitRaw_homogeneous polynomial10 0 2 (by decide) polynomial10_degree)
    polynomial11_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial10_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial10) x = eval polynomial12 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial10) polynomial12
    (splitRaw_homogeneous polynomial10 2 0 (by decide) polynomial10_degree)
    polynomial12_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial10_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial10 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial10
    (summed_exponents_le_five polynomial10_degree (by decide))
    (summed_exponents_le_five polynomial10_degree (by decide))
    (fun z hz => (polynomial10_split_0_2 z).symm ▸ polynomial11_nonnegative z hz)
    (fun z hz => (polynomial10_split_2_0 z).symm ▸ polynomial12_nonnegative z hz) x hx


private noncomputable def polynomial17 : Polynomial := [
  ((0, 0, 0, 0, 5), 4612562980176744990757617664),
  ((0, 0, 0, 1, 4), 19111109852355527507192053760),
  ((0, 0, 0, 2, 3), 32321877859181016783792373760),
  ((0, 0, 0, 3, 2), 28332921319539761969658593280),
  ((0, 0, 0, 4, 1), 13035365186199204368870277120),
  ((0, 0, 0, 5, 0), 2428870079179068564079378432),
  ((0, 0, 1, 0, 4), 28842487743948134061252280320),
  ((0, 0, 1, 1, 3), 96828534641596480263825653760),
  ((0, 0, 1, 2, 2), 124608260303702236593337139200),
  ((0, 0, 1, 3, 1), 73702770002770597291722014720),
  ((0, 0, 1, 4, 0), 16550178026830101054457118720),
  ((0, 0, 2, 0, 3), 80910053712882479665585848320),
  ((0, 0, 2, 1, 2), 211149235619122289594356203520),
  ((0, 0, 2, 2, 1), 187842835663712263818602086400),
  ((0, 0, 2, 3, 0), 56326963929842796842587258880),
  ((0, 0, 3, 0, 2), 124576760594051273311240847360),
  ((0, 0, 3, 1, 1), 226037975295514846878645616640),
  ((0, 0, 3, 2, 0), 103588495811264838902376038400),
  ((0, 0, 4, 0, 1), 100924470153695216110550384640),
  ((0, 0, 4, 1, 0), 94308864072128788162076999680),
  ((0, 0, 5, 0, 0), 33027838508755033394400722944),
  ((0, 1, 0, 0, 4), 8317863333766928060267888640),
  ((0, 1, 0, 1, 3), 26696288677527599939888087040),
  ((0, 1, 0, 2, 2), 34127432168481988107430789120),
  ((0, 1, 0, 3, 1), 21111200196739405287784448000),
  ((0, 1, 0, 4, 0), 4829973742925216333472727040),
  ((0, 1, 1, 0, 3), 36520623748218156758377431040),
  ((0, 1, 1, 1, 2), 80905127754691505870329610240),
  ((0, 1, 1, 2, 1), 61898775427959354478821376000),
  ((0, 1, 1, 3, 0), 15032737979154179272380252160),
  ((0, 1, 2, 0, 2), 82487324258318800321071022080),
  ((0, 1, 2, 1, 1), 128042647166641090850633809920),
  ((0, 1, 2, 2, 0), 48262978740002428294476595200),
  ((0, 1, 3, 0, 1), 102534703797000288481113538560),
  ((0, 1, 3, 1, 0), 85948059926069775407219998720),
  ((0, 1, 4, 0, 0), 48970290713955956834403614720),
  ((0, 2, 0, 0, 3), 7528639144112442060172165120),
  ((0, 2, 0, 1, 2), 21088119932733318538115153920),
  ((0, 2, 0, 2, 1), 21553735091571812442361036800),
  ((0, 2, 0, 3, 0), 6783273824227877317173575680),
  ((0, 2, 1, 0, 2), 6682020160820697630853038080),
  ((0, 2, 1, 1, 1), 602441937871747550197841920),
  ((0, 2, 1, 2, 0), -6448743847232235035741388800),
  ((0, 2, 2, 0, 1), 6968665811561032848339107840),
  ((0, 2, 2, 1, 0), -6922337889813829242501201920),
  ((0, 2, 3, 0, 0), 11897494039371572871367229440),
  ((0, 3, 0, 0, 2), 9784220503416405600847790080),
  ((0, 3, 0, 1, 1), 20982529145109413537859502080),
  ((0, 3, 0, 2, 0), 10230357703468181751982981120),
  ((0, 3, 1, 0, 1), -2503260101020842375501578240),
  ((0, 3, 1, 1, 0), -6628529152607299129395118080),
  ((0, 3, 2, 0, 0), -10204120459779836203300290560),
  ((0, 4, 0, 0, 1), 8533376263955067891215237120),
  ((0, 4, 0, 1, 0), 8312730964327164102741852160),
  ((0, 4, 1, 0, 0), -668478153173719998927994880),
  ((0, 5, 0, 0, 0), 2267051753962961933558611968),
  ((1, 0, 0, 0, 4), 15159404803827330060596019200),
  ((1, 0, 0, 1, 3), 50073703998883893381200609280),
  ((1, 0, 0, 2, 2), 64287708213555404269399572480),
  ((1, 0, 0, 3, 1), 38641723465416469289096970240),
  ((1, 0, 0, 4, 0), 8736708504226844573800857600),
  ((1, 0, 1, 0, 3), 78287118307400424282642186240),
  ((1, 0, 1, 1, 2), 194702908915875863643123875840),
  ((1, 0, 1, 2, 1), 166494407394447745531615641600),
  ((1, 0, 1, 3, 0), 47573134605997984076645007360),
  ((1, 0, 2, 0, 2), 179568310099597140191954862080),
  ((1, 0, 2, 1, 1), 311399740073275574112401489920),
  ((1, 0, 2, 2, 0), 135763814971266457765360435200),
  ((1, 0, 3, 0, 1), 202922429402927147134809538560),
  ((1, 0, 3, 1, 0), 183043858713551567820915998720),
  ((1, 0, 4, 0, 0), 87693257990562360213603614720),
  ((1, 1, 0, 0, 3), 20121124019987487638704619520),
  ((1, 1, 0, 1, 2), 49272724577877908751311175680),
  ((1, 1, 0, 2, 1), 43955733024198910639802941440),
  ((1, 1, 0, 3, 0), 12363132262436587912707440640),
  ((1, 1, 1, 0, 2), 52248384264728541465526927360),
  ((1, 1, 1, 1, 1), 63674486623900138868037386240),
  ((1, 1, 1, 2, 0), 12679597241058162852338073600),
  ((1, 1, 2, 0, 1), 91110645816644581059125575680),
  ((1, 1, 2, 1, 0), 56361789830117208237444956160),
  ((1, 1, 3, 0, 0), 69361416055139262333326458880),
  ((1, 2, 0, 0, 2), 19590322433129310895713812480),
  ((1, 2, 0, 1, 1), 38521574379070544639919390720),
  ((1, 2, 0, 2, 0), 16815361433483029109119385600),
  ((1, 2, 1, 0, 1), -12159156445897900161310392320),
  ((1, 2, 1, 1, 0), -29000008852799800982991011840),
  ((1, 2, 2, 0, 0), -20813341591188691333341511680),
  ((1, 3, 0, 0, 1), 22396617283386015874023424000),
  ((1, 3, 0, 1, 0), 20748460054148010960129884160),
  ((1, 3, 1, 0, 0), -10753798204193755883288657920),
  ((1, 4, 0, 0, 0), 8092085664699260314268467200),
  ((2, 0, 0, 0, 3), 19754894391229233260008570880),
  ((2, 0, 0, 1, 2), 48874726345271946857624371200),
  ((2, 0, 0, 2, 1), 42400978907140927801870254080),
  ((2, 0, 0, 3, 0), 12049899855145193317009981440),
  ((2, 0, 1, 0, 2), 77272231454775227219160596480),
  ((2, 0, 1, 1, 1), 125024742232391904326812958720),
  ((2, 0, 1, 2, 0), 49481137404108206872566169600),
  ((2, 0, 2, 0, 1), 131831429973678433920446627840),
  ((2, 0, 2, 1, 0), 110309192633481519989606318080),
  ((2, 0, 3, 0, 0), 81582644012087994253511229440),
  ((2, 1, 0, 0, 2), 19091038547896677293254246400),
  ((2, 1, 0, 1, 1), 31330275714713611515000258560),
  ((2, 1, 0, 2, 0), 11008683467267437426659819520),
  ((2, 1, 1, 0, 1), 11426102359171597402510458880),
  ((2, 1, 1, 1, 0), -11040924246464168379170160640),
  ((2, 1, 2, 0, 0), 10806466921794917707882168320),
  ((2, 2, 0, 0, 1), 18931251945941233744205578240),
  ((2, 2, 0, 1, 0), 14797952317993397573365268480),
  ((2, 2, 1, 0, 0), -22920430629850850902335815680),
  ((2, 3, 0, 0, 0), 9550151412455003023118172160),
  ((3, 0, 0, 0, 2), 12828256505618731311741009920),
  ((3, 0, 0, 1, 1), 20853921517979903039645941760),
  ((3, 0, 0, 2, 0), 7944278259849231302876200960),
  ((3, 0, 1, 0, 1), 31835007185077784738434908160),
  ((3, 0, 1, 1, 0), 22059615197114967024541368320),
  ((3, 0, 2, 0, 0), 29595651764428202019588669440),
  ((3, 1, 0, 0, 1), 8159491444544622814497341440),
  ((3, 1, 0, 1, 0), 3935743431425565740603801600),
  ((3, 1, 1, 0, 0), -11169316950699978053616926720),
  ((3, 2, 0, 0, 0), 3554884230015187134174986240),
  ((4, 0, 0, 0, 1), 4012832506180585863952465920),
  ((4, 0, 0, 1, 0), 2494258504997174875479080960),
  ((4, 0, 1, 0, 0), 3071055802288037327661957120),
  ((4, 1, 0, 0, 0), -72001145423372833322434560),
  ((5, 0, 0, 0, 0), 195136900762752777401139200)
]


private theorem polynomial17_degree : ∀ t ∈ polynomial17, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial18 : Polynomial := [
  ((0, 0, 0, 0, 5), 147602015365655839704243765248),
  ((0, 0, 0, 1, 4), 611555515275376880230145720320),
  ((0, 0, 0, 2, 3), 1034300091493792537081355960320),
  ((0, 0, 0, 3, 2), 906653482225272383029074984960),
  ((0, 0, 0, 4, 1), 417131685958374539803848867840),
  ((0, 0, 0, 5, 0), 77723842533730194050540109824),
  ((0, 0, 1, 0, 4), 594565617243440993944322703360),
  ((0, 0, 1, 1, 3), 1976397173105985283259419852800),
  ((0, 0, 1, 2, 2), 2539771079554947595212286853120),
  ((0, 0, 1, 3, 1), 1517023523192160041272103403520),
  ((0, 0, 1, 4, 0), 342082428316085078206877532160),
  ((0, 0, 2, 0, 3), 999674532841704627873083555840),
  ((0, 0, 2, 1, 2), 2505139866452376912022407741440),
  ((0, 0, 2, 2, 1), 2170362769465947445918275993600),
  ((0, 0, 2, 3, 0), 625143805865798827457128693760),
  ((0, 0, 3, 0, 2), 894121302066428707456050790400),
  ((0, 0, 3, 1, 1), 1502662374180548395269347082240),
  ((0, 0, 3, 2, 0), 622532353630012855652376903680),
  ((0, 0, 4, 0, 1), 432915911850381525911433379840),
  ((0, 0, 4, 1, 0), 350037575840209198600285061120),
  ((0, 0, 5, 0, 0), 85290076403091968831501893632),
  ((0, 1, 0, 0, 4), 266171626680541697928572436480),
  ((0, 1, 0, 1, 3), 854281237680883198076418785280),
  ((0, 1, 0, 2, 2), 1092077829391423619437785251840),
  ((0, 1, 0, 3, 1), 675558406295660969209102336000),
  ((0, 1, 0, 4, 0), 154559159773606922671127265280),
  ((0, 1, 1, 0, 3), 825246432583088654059548180480),
  ((0, 1, 1, 1, 2), 1969301881922530287144958689280),
  ((0, 1, 1, 2, 1), 1680099929777647669816695193600),
  ((0, 1, 1, 3, 0), 457588570041758942507638456320),
  ((0, 1, 2, 0, 2), 1001632208721675299082563747840),
  ((0, 1, 2, 1, 1), 1537560947821702612516864000000),
  ((0, 1, 2, 2, 0), 528452513247540027831542087680),
  ((0, 1, 3, 0, 1), 572383040691520394464591872000),
  ((0, 1, 3, 1, 0), 341874882183715503779998597120),
  ((0, 1, 4, 0, 0), 101628527140959047278636564480),
  ((0, 2, 0, 0, 3), 240916452611598145925509283840),
  ((0, 2, 0, 1, 2), 674819837847466193219684925440),
  ((0, 2, 0, 2, 1), 689719522930297998155553177600),
  ((0, 2, 0, 3, 0), 217064762375292074149554421760),
  ((0, 2, 1, 0, 2), 576554906737118630934342533120),
  ((0, 2, 1, 1, 1), 1016800469971199810620421570560),
  ((0, 2, 1, 2, 0), 387877268210756963523320872960),
  ((0, 2, 2, 0, 1), 405273144737831304553006366720),
  ((0, 2, 2, 1, 0), 184547683506618063886116454400),
  ((0, 2, 3, 0, 0), -220874877522545586061967360),
  ((0, 3, 0, 0, 2), 313095056109324979227129282560),
  ((0, 3, 0, 1, 1), 671440932643501233211504066560),
  ((0, 3, 0, 2, 0), 327371446510981816063455395840),
  ((0, 3, 1, 0, 1), 506083919276790867029749923840),
  ((0, 3, 1, 1, 0), 425958315275221716505156648960),
  ((0, 3, 2, 0, 0), 78339875737239225092590796800),
  ((0, 4, 0, 0, 1), 273068040446562172518887587840),
  ((0, 4, 0, 1, 0), 266007390858469251287739269120),
  ((0, 4, 1, 0, 0), 170668489866257434701841039360),
  ((0, 5, 0, 0, 0), 72545656126814781873875582976),
  ((1, 0, 0, 0, 4), 485100953722474561939072614400),
  ((1, 0, 0, 1, 3), 1602358527964284588198419496960),
  ((1, 0, 0, 2, 2), 2057206662833772936620786319360),
  ((1, 0, 0, 3, 1), 1236535150893327017251103047680),
  ((1, 0, 0, 4, 0), 279574672135259026361627443200),
  ((1, 0, 1, 0, 3), 1574531877238206590741548892160),
  ((1, 0, 1, 1, 2), 3903610135900060358310960824320),
  ((1, 0, 1, 2, 1), 3367202246698346498742697328640),
  ((1, 0, 1, 3, 0), 958980269894953151829639168000),
  ((1, 0, 2, 0, 2), 2011256134379639940425564815360),
  ((1, 0, 2, 1, 1), 3308766408609970060962866135040),
  ((1, 0, 2, 2, 0), 1322070189166461197814543155200),
  ((1, 0, 3, 0, 1), 1217082144228239375626592583680),
  ((1, 0, 3, 1, 0), 924616398980067944141999308800),
  ((1, 0, 4, 0, 0), 267159239830036871289136742400),
  ((1, 1, 0, 0, 3), 643875968639599604438547824640),
  ((1, 1, 0, 1, 2), 1576727186492093080041957621760),
  ((1, 1, 0, 2, 1), 1406583456774365140473694126080),
  ((1, 1, 0, 3, 0), 395620232397970813206638100480),
  ((1, 1, 1, 0, 2), 1462864466095794612111272837120),
  ((1, 1, 1, 1, 1), 2251482166112659650366018682880),
  ((1, 1, 1, 2, 0), 740965121728387537129229516800),
  ((1, 1, 2, 0, 1), 1071857478200054626868600504320),
  ((1, 1, 2, 1, 0), 484857218295693113214820679680),
  ((1, 1, 3, 0, 0), 111366723675910613095405322240),
  ((1, 2, 0, 0, 2), 626890317860137948662841999360),
  ((1, 2, 0, 1, 1), 1232690380130257428477420503040),
  ((1, 2, 0, 2, 0), 538091565871456931491820339200),
  ((1, 2, 1, 0, 1), 880491126468162359372158074880),
  ((1, 2, 1, 1, 0), 531925940954307710358378250240),
  ((1, 2, 2, 0, 0), -36177777724595176780773457920),
  ((1, 3, 0, 0, 1), 716691753068352507968749568000),
  ((1, 3, 0, 1, 0), 663950721732736350724156293120),
  ((1, 3, 1, 0, 0), 345832711273652565980563374080),
  ((1, 4, 0, 0, 0), 258946741270376330056590950400),
  ((2, 0, 0, 0, 3), 632156620519335464320274268160),
  ((2, 0, 0, 1, 2), 1563991243048702299443979878400),
  ((2, 0, 0, 2, 1), 1356831325028509689659848130560),
  ((2, 0, 0, 3, 0), 385596795364646186144319406080),
  ((2, 0, 1, 0, 2), 1541812320042750472198637486080),
  ((2, 0, 1, 1, 1), 2501680287153688253469011476480),
  ((2, 0, 1, 2, 0), 967837133942010308787615825920),
  ((2, 0, 2, 0, 1), 1297510274230330120537301319680),
  ((2, 0, 2, 1, 0), 912529765640085993470411407360),
  ((2, 0, 3, 0, 0), 316075326865948256328703016960),
  ((2, 1, 0, 0, 2), 610913233532693673384135884800),
  ((2, 1, 0, 1, 1), 1002568822870835568480008273920),
  ((2, 1, 0, 2, 0), 352277870952557997653114224640),
  ((2, 1, 1, 0, 1), 788617700016865038254745845760),
  ((2, 1, 1, 1, 0), 296879686232362028280966021120),
  ((2, 1, 2, 0, 0), -51071520804334200219479572480),
  ((2, 2, 0, 0, 1), 605800062270119479814578503680),
  ((2, 2, 0, 1, 0), 473534474175788722347688591360),
  ((2, 2, 1, 0, 0), 91680377720226530672299212800),
  ((2, 3, 0, 0, 0), 305604845198560096739781509120),
  ((3, 0, 0, 0, 2), 410504208179799401975712317440),
  ((3, 0, 0, 1, 1), 667325488575356897268670136320),
  ((3, 0, 0, 2, 0), 254216904315175401692038430720),
  ((3, 0, 1, 0, 1), 639911978073958520846915993600),
  ((3, 0, 1, 1, 0), 415925738056648524242322718720),
  ((3, 0, 2, 0, 0), 175849752349947288801173831680),
  ((3, 1, 0, 0, 1), 261103726225427930063914926080),
  ((3, 1, 0, 1, 0), 125943789805618103699321651200),
  ((3, 1, 1, 0, 0), -64952775850713660564271267840),
  ((3, 2, 0, 0, 0), 113756295360485988293599559680),
  ((4, 0, 0, 0, 1), 128410640197778747646478909440),
  ((4, 0, 0, 1, 0), 79816272159909596015330590720),
  ((4, 0, 1, 0, 0), 47984874509834631909432360960),
  ((4, 1, 0, 0, 0), -2304036653547930666317905920),
  ((5, 0, 0, 0, 0), 6244380824408088876836454400)
]


private theorem polynomial18_degree : ∀ t ∈ polynomial18, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial19 : Polynomial := [
  ((0, 0, 0, 0, 5), 4723264491700986870535800487936),
  ((0, 0, 0, 1, 4), 19569776488812060167364663050240),
  ((0, 0, 0, 2, 3), 33097602927801361186603390730240),
  ((0, 0, 0, 3, 2), 29012911431208716256930399518720),
  ((0, 0, 0, 4, 1), 13348213950667985273723163770880),
  ((0, 0, 0, 5, 0), 2487162961079366209617283514368),
  ((0, 0, 1, 0, 4), 19026099751790111806218326507520),
  ((0, 0, 1, 1, 3), 63244709539391529064301435289600),
  ((0, 0, 1, 2, 2), 81272674545758323046793179299840),
  ((0, 0, 1, 3, 1), 48544752742149121320707308912640),
  ((0, 0, 1, 4, 0), 10946637706114722502620081029120),
  ((0, 0, 2, 0, 3), 31989585050934548091938673786880),
  ((0, 0, 2, 1, 2), 80164475726476061184717047726080),
  ((0, 0, 2, 2, 1), 69451608622910318269384831795200),
  ((0, 0, 2, 3, 0), 20004601787705562478628118200320),
  ((0, 0, 3, 0, 2), 28611881666125718638593625292800),
  ((0, 0, 3, 1, 1), 48085195973777548648619106631680),
  ((0, 0, 3, 2, 0), 19921035316160411380876060917760),
  ((0, 0, 4, 0, 1), 13853309179212208829165868154880),
  ((0, 0, 4, 1, 0), 11201202426886694355209121955840),
  ((0, 0, 5, 0, 0), 2729282444898943002608060596224),
  ((0, 1, 0, 0, 4), 12020361286448260157882320814080),
  ((0, 1, 0, 1, 3), 39306236250322684580397412515840),
  ((0, 1, 0, 2, 2), 50388551875603144896937145139200),
  ((0, 1, 0, 3, 1), 30593496915023807783363286138880),
  ((0, 1, 0, 4, 0), 6946141310541855184524075335680),
  ((0, 1, 1, 0, 3), 38396452957140723916817553162240),
  ((0, 1, 1, 1, 2), 93966592285161450327294712217600),
  ((0, 1, 1, 2, 1), 80756834823615906696950280355840),
  ((0, 1, 1, 3, 0), 22665101438987393509396441989120),
  ((0, 1, 2, 0, 2), 48206213489621043832130057011200),
  ((0, 1, 2, 1, 1), 77541237702906762775675682160640),
  ((0, 1, 2, 2, 0), 29608363238624019610337363886080),
  ((0, 1, 3, 0, 1), 28631442958716156321458951290880),
  ((0, 1, 3, 1, 0), 20263860498620535166751966494720),
  ((0, 1, 4, 0, 0), 5900604271535934697084372910080),
  ((0, 2, 0, 0, 3), 12135592334164265717474651013120),
  ((0, 2, 0, 1, 2), 30524306139106092581644979404800),
  ((0, 2, 0, 2, 1), 27625074437865382626312763473920),
  ((0, 2, 0, 3, 0), 7986254321103272588004095426560),
  ((0, 2, 1, 0, 2), 28649853543005309721954022850560),
  ((0, 2, 1, 1, 1), 46159703385900381715643613839360),
  ((0, 2, 1, 2, 0), 16773436191049238475521329725440),
  ((0, 2, 2, 0, 1), 22197127177345728415671265525760),
  ((0, 2, 2, 1, 0), 12655477339539177364570788331520),
  ((0, 2, 3, 0, 0), 3417769405314690590704370974720),
  ((0, 3, 0, 0, 2), 7845611262727824012999277936640),
  ((0, 3, 0, 1, 1), 14296102496879804509750411919360),
  ((0, 3, 0, 2, 0), 5887831150600688587601713561600),
  ((0, 3, 1, 0, 1), 11260418895343107142014279352320),
  ((0, 3, 1, 1, 0), 6682758722074159917547294556160),
  ((0, 3, 2, 0, 0), 667761318233028547574046392320),
  ((0, 4, 0, 0, 1), 3970148444416481676025218990080),
  ((0, 4, 0, 1, 0), 3218505297465044048148472791040),
  ((0, 4, 1, 0, 0), 1182427355038515005399729438720),
  ((0, 5, 0, 0, 0), 754793882127097355174366150656),
  ((1, 0, 0, 0, 4), 15523230519119185982050323660800),
  ((1, 0, 0, 1, 3), 51275472894857106822349423902720),
  ((1, 0, 0, 2, 2), 65830613210680733971865162219520),
  ((1, 0, 0, 3, 1), 39569124828586464552035297525760),
  ((1, 0, 0, 4, 0), 8946389508328288843572078182400),
  ((1, 0, 1, 0, 3), 50385020071622610903729564549120),
  ((1, 0, 1, 1, 2), 124915524348801931465950746378240),
  ((1, 0, 1, 2, 1), 107750471894347087959766314516480),
  ((1, 0, 1, 3, 0), 30687368636638500858548453376000),
  ((1, 0, 2, 0, 2), 64360196300148478093618074091520),
  ((1, 0, 2, 1, 1), 105880525075519041950811716321280),
  ((1, 0, 2, 2, 0), 42306246053326758330065380966400),
  ((1, 0, 3, 0, 1), 38946628615303660020050962677760),
  ((1, 0, 3, 1, 0), 29587724767362174212543977881600),
  ((1, 0, 4, 0, 0), 8549095674561179881252375756800),
  ((1, 1, 0, 0, 3), 30531027354852328529265541775360),
  ((1, 1, 0, 1, 2), 75275354761431962862878678056960),
  ((1, 1, 0, 2, 1), 65923937709302152316694246195200),
  ((1, 1, 0, 3, 0), 18669021170036210967924430602240),
  ((1, 1, 1, 0, 2), 72743825698900728904136764948480),
  ((1, 1, 1, 1, 1), 116077483846720578516864666173440),
  ((1, 1, 1, 2, 0), 42826230233798530475271378698240),
  ((1, 1, 2, 0, 1), 58670048426571437887091250298880),
  ((1, 1, 2, 1, 0), 36958667993213841602490295910400),
  ((1, 1, 3, 0, 0), 11896278038524914012044981698560),
  ((1, 2, 0, 0, 2), 24641835275719388010866005770240),
  ((1, 2, 0, 1, 1), 41918435932783994057947579678720),
  ((1, 2, 0, 2, 0), 16042384165776793054993312645120),
  ((1, 2, 1, 0, 1), 35019699685790143987379181977600),
  ((1, 2, 1, 1, 0), 18987700220711818717178227589120),
  ((1, 2, 2, 0, 0), 3113827501732626313470311137280),
  ((1, 3, 0, 0, 1), 12900982468303960993502267965440),
  ((1, 3, 0, 1, 0), 9232464512563225962315283169280),
  ((1, 3, 1, 0, 0), 2105098548805212693080309760000),
  ((1, 4, 0, 0, 0), 2466862150513606420271726592000),
  ((2, 0, 0, 0, 3), 20229011856618734858248776581120),
  ((2, 0, 0, 1, 2), 50047719777558473582207356108800),
  ((2, 0, 0, 2, 1), 43418602400912310069115140177920),
  ((2, 0, 0, 3, 0), 12339097451668677956618220994560),
  ((2, 0, 1, 0, 2), 49337994241368015110356399554560),
  ((2, 0, 1, 1, 1), 80053769188918024111008367247360),
  ((2, 0, 1, 2, 0), 30970788286144329881203706429440),
  ((2, 0, 2, 0, 1), 41520328775370563857193642229760),
  ((2, 0, 2, 1, 0), 29200952500482751791053165035520),
  ((2, 0, 3, 0, 0), 10114410459710344202518496542720),
  ((2, 1, 0, 0, 2), 29478813729153470068980365393920),
  ((2, 1, 0, 1, 1), 48072724617550500164576298926080),
  ((2, 1, 0, 2, 0), 17838857342369347243667672268800),
  ((2, 1, 1, 0, 1), 43333658147819849612727901224960),
  ((2, 1, 1, 1, 0), 24714510406436921616126946836480),
  ((2, 1, 2, 0, 0), 7623643779928122658944670760960),
  ((2, 2, 0, 0, 1), 17276600657064606047081573908480),
  ((2, 2, 0, 1, 0), 10642107812416804876301096714240),
  ((2, 2, 1, 0, 0), 1477850377816746723488636600320),
  ((2, 3, 0, 0, 0), 2781973278411245465564149186560),
  ((3, 0, 0, 0, 2), 13136134661753580863222794158080),
  ((3, 0, 0, 1, 1), 21354415634411420712597444362240),
  ((3, 0, 0, 2, 0), 8134940938085612854145229783040),
  ((3, 0, 1, 0, 1), 20477183298366672667101311795200),
  ((3, 0, 1, 1, 0), 13309623617812752775754326999040),
  ((3, 0, 2, 0, 0), 5627192075198313241637562613760),
  ((3, 1, 0, 0, 1), 12395940592264686730397289021440),
  ((3, 1, 0, 1, 0), 7123342055124103804170304225280),
  ((3, 1, 1, 0, 0), 2031787555017997873175330816000),
  ((3, 2, 0, 0, 0), 1335871655923001235173539840000),
  ((4, 0, 0, 0, 1), 4109140486328919924687325102080),
  ((4, 0, 0, 1, 0), 2554120709117107072490578903040),
  ((4, 0, 1, 0, 0), 1535515984314708221101835550720),
  ((4, 1, 0, 0, 0), 462685879495880219485829857280),
  ((5, 0, 0, 0, 0), 199820186381058844058766540800)
]


private theorem polynomial19_degree : ∀ t ∈ polynomial19, degree t.1 = 5 := by decide +kernel

private theorem polynomial19_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial19 x :=
  eval_nonnegative polynomial19 (by decide +kernel) x hx


private noncomputable def polynomial20 : Polynomial := [
  ((0, 0, 0, 0, 5), 4723264491700986870535800487936),
  ((0, 0, 0, 1, 4), 19569776488812060167364663050240),
  ((0, 0, 0, 2, 3), 33097602927801361186603390730240),
  ((0, 0, 0, 3, 2), 29012911431208716256930399518720),
  ((0, 0, 0, 4, 1), 13348213950667985273723163770880),
  ((0, 0, 0, 5, 0), 2487162961079366209617283514368),
  ((0, 0, 1, 0, 4), 19026099751790111806218326507520),
  ((0, 0, 1, 1, 3), 63244709539391529064301435289600),
  ((0, 0, 1, 2, 2), 81272674545758323046793179299840),
  ((0, 0, 1, 3, 1), 48544752742149121320707308912640),
  ((0, 0, 1, 4, 0), 10946637706114722502620081029120),
  ((0, 0, 2, 0, 3), 31989585050934548091938673786880),
  ((0, 0, 2, 1, 2), 80164475726476061184717047726080),
  ((0, 0, 2, 2, 1), 69451608622910318269384831795200),
  ((0, 0, 2, 3, 0), 20004601787705562478628118200320),
  ((0, 0, 3, 0, 2), 28611881666125718638593625292800),
  ((0, 0, 3, 1, 1), 48085195973777548648619106631680),
  ((0, 0, 3, 2, 0), 19921035316160411380876060917760),
  ((0, 0, 4, 0, 1), 13853309179212208829165868154880),
  ((0, 0, 4, 1, 0), 11201202426886694355209121955840),
  ((0, 0, 5, 0, 0), 2729282444898943002608060596224),
  ((0, 1, 0, 0, 4), 8517492053777334333714317967360),
  ((0, 1, 0, 1, 3), 27336999605788262338445401128960),
  ((0, 1, 0, 2, 2), 34946490540525555822009128058880),
  ((0, 1, 0, 3, 1), 21617869001461151014691274752000),
  ((0, 1, 0, 4, 0), 4945893112755421525476072488960),
  ((0, 1, 1, 0, 3), 26407885842658836929905541775360),
  ((0, 1, 1, 1, 2), 63017660221520969188638678056960),
  ((0, 1, 1, 2, 1), 53763197752884725434134246195200),
  ((0, 1, 1, 3, 0), 14642834241336286160244430602240),
  ((0, 1, 2, 0, 2), 32052230679093609570642039930880),
  ((0, 1, 2, 1, 1), 49201950330294483600539648000000),
  ((0, 1, 2, 2, 0), 16910480423921280890609346805760),
  ((0, 1, 3, 0, 1), 18316257302128652622866939904000),
  ((0, 1, 3, 1, 0), 10939996229878896120959955107840),
  ((0, 1, 4, 0, 0), 3252112868510689512916370063360),
  ((0, 2, 0, 0, 3), 7709326483571140669616297082880),
  ((0, 2, 0, 1, 2), 21594234811118918183029917614080),
  ((0, 2, 0, 2, 1), 22071024733769535940977701683200),
  ((0, 2, 0, 3, 0), 6946072396009346372785741496320),
  ((0, 2, 1, 0, 2), 18449757015587796189898961059840),
  ((0, 2, 1, 1, 1), 32537615039078393939853490257920),
  ((0, 2, 1, 2, 0), 12412072582744222832746267934720),
  ((0, 2, 2, 0, 1), 12968740631610601745696203735040),
  ((0, 2, 2, 1, 0), 5905525872211778044355726540800),
  ((0, 2, 3, 0, 0), -7067996080721458753982955520),
  ((0, 3, 0, 0, 2), 10019041795498399335268137041920),
  ((0, 3, 0, 1, 1), 21486109844592039462768130129920),
  ((0, 3, 0, 2, 0), 10475886288351418114030572666880),
  ((0, 3, 1, 0, 1), 16194685416857307744951997562880),
  ((0, 3, 1, 1, 0), 13630666088807094928165012766720),
  ((0, 3, 2, 0, 0), 2506876023591655202962905497600),
  ((0, 4, 0, 0, 1), 8738177294289989520604402810880),
  ((0, 4, 0, 1, 0), 8512236507471016041207656611840),
  ((0, 4, 1, 0, 0), 5461391675720237910458913259520),
  ((0, 5, 0, 0, 0), 2321460996058073019964018655232),
  ((1, 0, 0, 0, 4), 12020361286448260157882320814080),
  ((1, 0, 0, 1, 3), 39306236250322684580397412515840),
  ((1, 0, 0, 2, 2), 50388551875603144896937145139200),
  ((1, 0, 0, 3, 1), 30593496915023807783363286138880),
  ((1, 0, 0, 4, 0), 6946141310541855184524075335680),
  ((1, 0, 1, 0, 3), 38396452957140723916817553162240),
  ((1, 0, 1, 1, 2), 93966592285161450327294712217600),
  ((1, 0, 1, 2, 1), 80756834823615906696950280355840),
  ((1, 0, 1, 3, 0), 22665101438987393509396441989120),
  ((1, 0, 2, 0, 2), 48206213489621043832130057011200),
  ((1, 0, 2, 1, 1), 77541237702906762775675682160640),
  ((1, 0, 2, 2, 0), 29608363238624019610337363886080),
  ((1, 0, 3, 0, 1), 28631442958716156321458951290880),
  ((1, 0, 3, 1, 0), 20263860498620535166751966494720),
  ((1, 0, 4, 0, 0), 5900604271535934697084372910080),
  ((1, 1, 0, 0, 3), 18011341981804734340633062277120),
  ((1, 1, 0, 1, 2), 46821869794992407463701239562240),
  ((1, 1, 0, 2, 1), 44576360042159378188556807700480),
  ((1, 1, 0, 3, 0), 13275996114376879384091951104000),
  ((1, 1, 1, 0, 2), 41855588473120509983679326453760),
  ((1, 1, 1, 1, 1), 68561329696880948345709789184000),
  ((1, 1, 1, 2, 0), 24267514530398423426813940203520),
  ((1, 1, 2, 0, 1), 30118460282811475775593811804160),
  ((1, 1, 2, 1, 0), 13663241364942867855792857415680),
  ((1, 1, 3, 0, 0), 1774799582733848350772502200320),
  ((1, 2, 0, 0, 2), 25058807779009806181507677552640),
  ((1, 2, 0, 1, 1), 51952210848972178049790923243520),
  ((1, 2, 0, 2, 0), 24323294486470438074914984427520),
  ((1, 2, 1, 0, 1), 38379886148776559367382525542400),
  ((1, 2, 1, 1, 0), 28956814188479565757981571153920),
  ((1, 2, 2, 0, 0), 3181469591793959975951982919680),
  ((1, 3, 0, 0, 1), 28943422637673619168708798709760),
  ((1, 3, 0, 1, 0), 27647684562665813694001813913600),
  ((1, 3, 1, 0, 0), 16456106731818916876606840504320),
  ((1, 4, 0, 0, 0), 9946800350471203830815501844480),
  ((2, 0, 0, 0, 3), 12135592334164265717474651013120),
  ((2, 0, 0, 1, 2), 30524306139106092581644979404800),
  ((2, 0, 0, 2, 1), 27625074437865382626312763473920),
  ((2, 0, 0, 3, 0), 7986254321103272588004095426560),
  ((2, 0, 1, 0, 2), 28649853543005309721954022850560),
  ((2, 0, 1, 1, 1), 46159703385900381715643613839360),
  ((2, 0, 1, 2, 0), 16773436191049238475521329725440),
  ((2, 0, 2, 0, 1), 22197127177345728415671265525760),
  ((2, 0, 2, 1, 0), 12655477339539177364570788331520),
  ((2, 0, 3, 0, 0), 3417769405314690590704370974720),
  ((2, 1, 0, 0, 2), 22431832300647556067129661849600),
  ((2, 1, 0, 1, 1), 43858179048494833000554891837440),
  ((2, 1, 0, 2, 0), 19284602737827338470616968724480),
  ((2, 1, 1, 0, 1), 32542813686268498864706494136320),
  ((2, 1, 1, 1, 0), 21108852111733140788105539747840),
  ((2, 1, 2, 0, 0), 892740407665544971973967216640),
  ((2, 2, 0, 0, 1), 35154268513236400310673221877760),
  ((2, 2, 0, 1, 0), 32491447876198506257972744683520),
  ((2, 2, 1, 0, 0), 17225515605909830694600284569600),
  ((2, 3, 0, 0, 0), 16534786972385705885639209123840),
  ((3, 0, 0, 0, 2), 7845611262727824012999277936640),
  ((3, 0, 0, 1, 1), 14296102496879804509750411919360),
  ((3, 0, 0, 2, 0), 5887831150600688587601713561600),
  ((3, 0, 1, 0, 1), 11260418895343107142014279352320),
  ((3, 0, 1, 1, 0), 6682758722074159917547294556160),
  ((3, 0, 2, 0, 0), 667761318233028547574046392320),
  ((3, 1, 0, 0, 1), 18860205087027892414699483955200),
  ((3, 1, 0, 1, 0), 16515577867157126422872499159040),
  ((3, 1, 1, 0, 0), 7354320291502907350117525749760),
  ((3, 2, 0, 0, 0), 13238831359386288310364982476800),
  ((4, 0, 0, 0, 1), 3970148444416481676025218990080),
  ((4, 0, 0, 1, 0), 3218505297465044048148472791040),
  ((4, 0, 1, 0, 0), 1182427355038515005399729438720),
  ((4, 1, 0, 0, 0), 5081076670757367131471934914560),
  ((5, 0, 0, 0, 0), 754793882127097355174366150656)
]


private theorem polynomial20_degree : ∀ t ∈ polynomial20, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial21 : Polynomial := [
  ((0, 0, 0, 0, 5), 151144463734431579857145615613952),
  ((0, 0, 0, 1, 4), 626232847641985925355669217607680),
  ((0, 0, 0, 2, 3), 1059123293689643557971308503367680),
  ((0, 0, 0, 3, 2), 928413165798678920221772784599040),
  ((0, 0, 0, 4, 1), 427142846421375528759141240668160),
  ((0, 0, 0, 5, 0), 79589214754539718707753072459776),
  ((0, 0, 1, 0, 4), 440697468889079138238922311598080),
  ((0, 0, 1, 1, 3), 1449307346322876662443949382696960),
  ((0, 0, 1, 2, 2), 1859506641380542061900836917739520),
  ((0, 0, 1, 3, 1), 1122601947897764357366377338634240),
  ((0, 0, 1, 4, 0), 254280493101922304449538456289280),
  ((0, 0, 2, 0, 3), 528854379017316205531684101160960),
  ((0, 0, 2, 1, 2), 1318210966072927588451085147176960),
  ((0, 0, 2, 2, 1), 1162286648876516637155974237388800),
  ((0, 0, 2, 3, 0), 332748067400409560093266322391040),
  ((0, 0, 3, 0, 2), 356531644625222094937611053301760),
  ((0, 0, 3, 1, 1), 605243484750969862607121500078080),
  ((0, 0, 3, 2, 0), 238877898444709332873048993300480),
  ((0, 0, 4, 0, 1), 140142339648197520926570824335360),
  ((0, 0, 4, 1, 0), 100379254250510958979794945966080),
  ((0, 0, 5, 0, 0), 16264056012698877190156285116416),
  ((0, 1, 0, 0, 4), 272559745720874698678858174955520),
  ((0, 1, 0, 1, 3), 874783987385224394830252836126720),
  ((0, 1, 0, 2, 2), 1118287697296817786304292097884160),
  ((0, 1, 0, 3, 1), 691771808046756832470120792064000),
  ((0, 1, 0, 4, 0), 158268579608173488815234319646720),
  ((0, 1, 1, 0, 3), 669224620956817892306210175057920),
  ((0, 1, 1, 1, 2), 1699298077500140888875176212561920),
  ((0, 1, 1, 2, 1), 1566483955526780757057434392985600),
  ((0, 1, 1, 3, 0), 456559664533679662493054617518080),
  ((0, 1, 2, 0, 2), 792070960774115199649954985410560),
  ((0, 1, 2, 1, 1), 1429884079537819118948408151244800),
  ((0, 1, 2, 2, 0), 585298275635711847185548805406720),
  ((0, 1, 3, 0, 1), 511162015972326949726131805224960),
  ((0, 1, 3, 1, 0), 390767969082431204635988291747840),
  ((0, 1, 4, 0, 0), 88422953260591057891905733918720),
  ((0, 2, 0, 0, 3), 246698447474276501427721506652160),
  ((0, 2, 0, 1, 2), 691015513955805381856957363650560),
  ((0, 2, 0, 2, 1), 706272791480625150111286453862400),
  ((0, 2, 0, 3, 0), 222274316672299083929143727882240),
  ((0, 2, 1, 0, 2), 776110118433327907131253954969600),
  ((0, 2, 1, 1, 1), 1551935113165672197250526090362880),
  ((0, 2, 1, 2, 0), 701435703164775634797407774965760),
  ((0, 2, 2, 0, 1), 911854885183379696833428906311680),
  ((0, 2, 2, 1, 0), 782967545467673272608773636096000),
  ((0, 2, 3, 0, 0), 253986080358385607250113598586880),
  ((0, 3, 0, 0, 2), 320609337455948778728580385341440),
  ((0, 3, 0, 1, 1), 687555515026945262808580164157440),
  ((0, 3, 0, 2, 0), 335228361227245379648978325340160),
  ((0, 3, 1, 0, 1), 818358313504276253237913740902400),
  ((0, 3, 1, 1, 0), 762873793899058545487930227425280),
  ((0, 3, 2, 0, 0), 380536421496426696355509960704000),
  ((0, 4, 0, 0, 1), 279621673417279664659340889948160),
  ((0, 4, 0, 1, 0), 272391568239072513318645011578880),
  ((0, 4, 1, 0, 0), 273099146496169648164464104570880),
  ((0, 5, 0, 0, 0), 74286751873858336638848596967424),
  ((1, 0, 0, 0, 4), 384651561166344325052234266050560),
  ((1, 0, 0, 1, 3), 1257799560010325906572717200506880),
  ((1, 0, 0, 2, 2), 1612433660019300636701988644454400),
  ((1, 0, 0, 3, 1), 978991901280761849067625156444160),
  ((1, 0, 0, 4, 0), 222276521937339365904770410741760),
  ((1, 0, 1, 0, 3), 902524719023127332119209847029760),
  ((1, 0, 1, 1, 2), 2252615393282461724655935228477440),
  ((1, 0, 1, 2, 1), 2005331117852404558168113408901120),
  ((1, 0, 1, 3, 0), 575057560853828366295814289489920),
  ((1, 0, 2, 0, 2), 920964877934010879978536488140800),
  ((1, 0, 2, 1, 1), 1584438225990079113369411156705280),
  ((1, 0, 2, 2, 0), 625593378043943048896530308136960),
  ((1, 0, 3, 0, 1), 504292848111911242532576349388800),
  ((1, 0, 3, 1, 0), 362126402458835129898112835911680),
  ((1, 0, 4, 0, 0), 74519561056707727462462400757760),
  ((1, 1, 0, 0, 3), 576362943417751498900257992867840),
  ((1, 1, 0, 1, 2), 1498299833439757038838439665991680),
  ((1, 1, 0, 2, 1), 1426443521349100102033817846415360),
  ((1, 1, 0, 3, 0), 424831875660060140290942435328000),
  ((1, 1, 1, 0, 2), 1471571264498241957547114904944640),
  ((1, 1, 1, 1, 1), 2759452022317204871124666170736640),
  ((1, 1, 1, 2, 0), 1166625656053428793226302544936960),
  ((1, 1, 2, 0, 1), 1549668003947083616131882072145920),
  ((1, 1, 2, 1, 0), 1236159387439195523630091531714560),
  ((1, 1, 3, 0, 0), 389173041454653337023035987722240),
  ((1, 2, 0, 0, 2), 801881848928313797808245681684480),
  ((1, 2, 0, 1, 1), 1662470747167109697593309543792640),
  ((1, 2, 0, 2, 0), 778345423567054018397279501680640),
  ((1, 2, 1, 0, 1), 2003362464988758669976142746746880),
  ((1, 2, 1, 1, 0), 1790397886023632109439792206315520),
  ((1, 2, 2, 0, 0), 897844735120623468725324123996160),
  ((1, 3, 0, 0, 1), 926189524405555813398681558712320),
  ((1, 3, 0, 1, 0), 884725906005306038208058045235200),
  ((1, 3, 1, 0, 0), 899892930139259715197901566115840),
  ((1, 4, 0, 0, 0), 318297611215078522586096059023360),
  ((2, 0, 0, 0, 3), 388338954693256502959188832419840),
  ((2, 0, 0, 1, 2), 976777796451394962612639340953600),
  ((2, 0, 0, 2, 1), 884002382011692244042008431165440),
  ((2, 0, 0, 3, 0), 255560138275304722816131053649920),
  ((2, 0, 1, 0, 2), 817306973498445852625338955202560),
  ((2, 0, 1, 1, 1), 1440286118950323435459176090828800),
  ((2, 0, 1, 2, 0), 576928622862025231138212775198720),
  ((2, 0, 2, 0, 1), 719153675014805020728407852318720),
  ((2, 0, 2, 1, 0), 530046218619766595285192582103040),
  ((2, 0, 3, 0, 0), 152283249565103088571671327539200),
  ((2, 1, 0, 0, 2), 717818633620721794148149179187200),
  ((2, 1, 0, 1, 1), 1403461729551834656017756538798080),
  ((2, 1, 0, 2, 0), 617107287610474831059742999183360),
  ((2, 1, 1, 0, 1), 1645621611403860791776847006269440),
  ((2, 1, 1, 1, 0), 1377467965826082452864816465838080),
  ((2, 1, 2, 0, 0), 679585060293138592144737309818880),
  ((2, 2, 0, 0, 1), 1124936592423564809941543100088320),
  ((2, 2, 0, 1, 0), 1039726332038352200255127829872640),
  ((2, 2, 1, 0, 0), 1069278024369071173624286591057920),
  ((2, 3, 0, 0, 0), 529113183116342588340454691962880),
  ((3, 0, 0, 0, 2), 251059560407290368415976893972480),
  ((3, 0, 0, 1, 1), 457475279900153744312013181419520),
  ((3, 0, 0, 2, 0), 188410596819222034803254833971200),
  ((3, 0, 1, 0, 1), 481929983717935992907420212920320),
  ((3, 0, 1, 1, 0), 371173385427700581446716699443200),
  ((3, 0, 2, 0, 0), 170087303752977793664452436951040),
  ((3, 1, 0, 0, 1), 603526562784892557270383486566400),
  ((3, 1, 0, 1, 0), 528498491749028045531919973089280),
  ((3, 1, 1, 0, 0), 541311728164407743533559851253760),
  ((3, 2, 0, 0, 0), 423642603500361225931679439257600),
  ((4, 0, 0, 0, 1), 127044750221327413632807007682560),
  ((4, 0, 0, 1, 0), 102992169518881409540751129313280),
  ((4, 0, 1, 0, 0), 100216064412734114189946629652480),
  ((4, 1, 0, 0, 0), 162594453464235748207101917265920),
  ((5, 0, 0, 0, 0), 24153404228067115365579716820992)
]


private theorem polynomial21_degree : ∀ t ∈ polynomial21, degree t.1 = 5 := by decide +kernel

private theorem polynomial21_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial21 x :=
  eval_nonnegative polynomial21 (by decide +kernel) x hx


private noncomputable def polynomial22 : Polynomial := [
  ((0, 0, 0, 0, 5), 151144463734431579857145615613952),
  ((0, 0, 0, 1, 4), 626232847641985925355669217607680),
  ((0, 0, 0, 2, 3), 1059123293689643557971308503367680),
  ((0, 0, 0, 3, 2), 928413165798678920221772784599040),
  ((0, 0, 0, 4, 1), 427142846421375528759141240668160),
  ((0, 0, 0, 5, 0), 79589214754539718707753072459776),
  ((0, 0, 1, 0, 4), 608835192057283577798986448240640),
  ((0, 0, 1, 1, 3), 2023830705260528930057645929267200),
  ((0, 0, 1, 2, 2), 2600725585464266337497381737594880),
  ((0, 0, 1, 3, 1), 1553432087748771882262633885204480),
  ((0, 0, 1, 4, 0), 350292406595671120083842592931840),
  ((0, 0, 2, 0, 3), 1023666721629905538942037561180160),
  ((0, 0, 2, 1, 2), 2565263223247233957910945527234560),
  ((0, 0, 2, 2, 1), 2222451475933130184620314617446400),
  ((0, 0, 2, 3, 0), 640147257206577999316099782410240),
  ((0, 0, 3, 0, 2), 915580213316022996434996009369600),
  ((0, 0, 3, 1, 1), 1538726271160881556755811412213760),
  ((0, 0, 3, 2, 0), 637473130117133164188033949368320),
  ((0, 0, 4, 0, 1), 443305893734790682533307780956160),
  ((0, 0, 4, 1, 0), 358438477660374219366691902586880),
  ((0, 0, 5, 0, 0), 87337038236766176083457939079168),
  ((0, 1, 0, 0, 4), 440697468889079138238922311598080),
  ((0, 1, 0, 1, 3), 1449307346322876662443949382696960),
  ((0, 1, 0, 2, 2), 1859506641380542061900836917739520),
  ((0, 1, 0, 3, 1), 1122601947897764357366377338634240),
  ((0, 1, 0, 4, 0), 254280493101922304449538456289280),
  ((0, 1, 1, 0, 3), 1446192895112446929820526229585920),
  ((0, 1, 1, 1, 2), 3573545786791569464929164376145920),
  ((0, 1, 1, 2, 1), 3082662639979285791566462556569600),
  ((0, 1, 1, 3, 0), 874432605067958577880010672046080),
  ((0, 1, 2, 0, 2), 1886206010839532247782766652948480),
  ((0, 1, 2, 1, 1), 3095320612026034072742351486320640),
  ((0, 1, 2, 2, 0), 1226777381958440240531800472944640),
  ((0, 1, 3, 0, 1), 1179671904303639807032486600376320),
  ((0, 1, 3, 1, 0), 891916894998810776668743086899200),
  ((0, 1, 4, 0, 0), 270376401488086472415306768711680),
  ((0, 2, 0, 0, 3), 528854379017316205531684101160960),
  ((0, 2, 0, 1, 2), 1318210966072927588451085147176960),
  ((0, 2, 0, 2, 1), 1162286648876516637155974237388800),
  ((0, 2, 0, 3, 0), 332748067400409560093266322391040),
  ((0, 2, 1, 0, 2), 1347118906977217369975711334400000),
  ((0, 2, 1, 1, 1), 2201576828968000056694320849223680),
  ((0, 2, 1, 2, 0), 847969115032544150052745154396160),
  ((0, 2, 2, 0, 1), 1208298940906158500714337859010560),
  ((0, 2, 2, 1, 0), 847461832985349060307922588794880),
  ((0, 2, 3, 0, 0), 322353663415611732951936826081280),
  ((0, 3, 0, 0, 2), 356531644625222094937611053301760),
  ((0, 3, 0, 1, 1), 605243484750969862607121500078080),
  ((0, 3, 0, 2, 0), 238877898444709332873048993300480),
  ((0, 3, 1, 0, 1), 609976701213253217686434789457920),
  ((0, 3, 1, 1, 0), 412266064921656467202371275980800),
  ((0, 3, 2, 0, 0), 197164694781612231721119131893760),
  ((0, 4, 0, 0, 1), 140142339648197520926570824335360),
  ((0, 4, 0, 1, 0), 100379254250510958979794945966080),
  ((0, 4, 1, 0, 0), 74217606866397714009657117245440),
  ((0, 5, 0, 0, 0), 16264056012698877190156285116416),
  ((1, 0, 0, 0, 4), 384651561166344325052234266050560),
  ((1, 0, 0, 1, 3), 1257799560010325906572717200506880),
  ((1, 0, 0, 2, 2), 1612433660019300636701988644454400),
  ((1, 0, 0, 3, 1), 978991901280761849067625156444160),
  ((1, 0, 0, 4, 0), 222276521937339365904770410741760),
  ((1, 0, 1, 0, 3), 1228686494628503165338161701191680),
  ((1, 0, 1, 1, 2), 3006930953125166410473430790963200),
  ((1, 0, 1, 2, 1), 2584218714355709014302408971386880),
  ((1, 0, 1, 3, 0), 725283246047596592300686143651840),
  ((1, 0, 2, 0, 2), 1542598831667873402628161824358400),
  ((1, 0, 2, 1, 1), 2481319606493016408821621829140480),
  ((1, 0, 2, 2, 0), 947467623635968627530795644354560),
  ((1, 0, 3, 0, 1), 916206174678917002286686441308160),
  ((1, 0, 3, 1, 0), 648443535955857125336062927831040),
  ((1, 0, 4, 0, 0), 188819336689149910306699933122560),
  ((1, 1, 0, 0, 3), 902524719023127332119209847029760),
  ((1, 1, 0, 1, 2), 2252615393282461724655935228477440),
  ((1, 1, 0, 2, 1), 2005331117852404558168113408901120),
  ((1, 1, 0, 3, 0), 575057560853828366295814289489920),
  ((1, 1, 1, 0, 2), 2212288247237801562367031047618560),
  ((1, 1, 1, 1, 1), 3578300881643111582352978456084480),
  ((1, 1, 1, 2, 0), 1335747856122343402359818687610880),
  ((1, 1, 2, 0, 1), 1856204626543359115839530650828800),
  ((1, 1, 2, 1, 0), 1191277165772871573696780110397440),
  ((1, 1, 3, 0, 0), 406035466702041394225759901450240),
  ((1, 2, 0, 0, 2), 920964877934010879978536488140800),
  ((1, 2, 0, 1, 1), 1584438225990079113369411156705280),
  ((1, 2, 0, 2, 0), 625593378043943048896530308136960),
  ((1, 2, 1, 0, 1), 1476089084724383839063576024186880),
  ((1, 2, 1, 1, 0), 936599027313815255758585483755520),
  ((1, 2, 2, 0, 0), 351275951753688905686205815848960),
  ((1, 3, 0, 0, 1), 504292848111911242532576349388800),
  ((1, 3, 0, 1, 0), 362126402458835129898112835911680),
  ((1, 3, 1, 0, 0), 206983446999008482676663218339840),
  ((1, 4, 0, 0, 0), 74519561056707727462462400757760),
  ((2, 0, 0, 0, 3), 388338954693256502959188832419840),
  ((2, 0, 0, 1, 2), 976777796451394962612639340953600),
  ((2, 0, 0, 2, 1), 884002382011692244042008431165440),
  ((2, 0, 0, 3, 0), 255560138275304722816131053649920),
  ((2, 0, 1, 0, 2), 916795313376169911102528731217920),
  ((2, 0, 1, 1, 1), 1477110508348812214900595642859520),
  ((2, 0, 1, 2, 0), 536749958113575631216682551214080),
  ((2, 0, 2, 0, 1), 710308069675063309301480496824320),
  ((2, 0, 2, 1, 0), 404975274865253675666265226608640),
  ((2, 0, 3, 0, 0), 109368620970070098902539871191040),
  ((2, 1, 0, 0, 2), 817306973498445852625338955202560),
  ((2, 1, 0, 1, 1), 1440286118950323435459176090828800),
  ((2, 1, 0, 2, 0), 576928622862025231138212775198720),
  ((2, 1, 1, 0, 1), 1230993088655359291136784403005440),
  ((2, 1, 1, 1, 0), 742716908652983928275953862574080),
  ((2, 1, 2, 0, 0), 178336777977753867905393282252800),
  ((2, 2, 0, 0, 1), 719153675014805020728407852318720),
  ((2, 2, 0, 1, 0), 530046218619766595285192582103040),
  ((2, 2, 1, 0, 0), 234114437097479939285290655416320),
  ((2, 3, 0, 0, 0), 152283249565103088571671327539200),
  ((3, 0, 0, 0, 2), 251059560407290368415976893972480),
  ((3, 0, 0, 1, 1), 457475279900153744312013181419520),
  ((3, 0, 0, 2, 0), 188410596819222034803254833971200),
  ((3, 0, 1, 0, 1), 360333404650979428544456939274240),
  ((3, 0, 1, 1, 0), 213848279106373117361513425797120),
  ((3, 0, 2, 0, 0), 21368362183456913522369484554240),
  ((3, 1, 0, 0, 1), 481929983717935992907420212920320),
  ((3, 1, 0, 1, 0), 371173385427700581446716699443200),
  ((3, 1, 1, 0, 0), 139037486847503431124249896550400),
  ((3, 2, 0, 0, 0), 170087303752977793664452436951040),
  ((4, 0, 0, 0, 1), 127044750221327413632807007682560),
  ((4, 0, 0, 1, 0), 102992169518881409540751129313280),
  ((4, 0, 1, 0, 0), 37837675361232480172791342039040),
  ((4, 1, 0, 0, 0), 100216064412734114189946629652480),
  ((5, 0, 0, 0, 0), 24153404228067115365579716820992)
]


private theorem polynomial22_degree : ∀ t ∈ polynomial22, degree t.1 = 5 := by decide +kernel

private theorem polynomial22_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial22 x :=
  eval_nonnegative polynomial22 (by decide +kernel) x hx


private theorem polynomial20_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial20) x = eval polynomial21 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial20) polynomial21
    (splitRaw_homogeneous polynomial20 1 2 (by decide) polynomial20_degree)
    polynomial21_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial20_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial20) x = eval polynomial22 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial20) polynomial22
    (splitRaw_homogeneous polynomial20 2 1 (by decide) polynomial20_degree)
    polynomial22_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial20_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial20 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial20
    (summed_exponents_le_five polynomial20_degree (by decide))
    (summed_exponents_le_five polynomial20_degree (by decide))
    (fun z hz => (polynomial20_split_1_2 z).symm ▸ polynomial21_nonnegative z hz)
    (fun z hz => (polynomial20_split_2_1 z).symm ▸ polynomial22_nonnegative z hz) x hx


private theorem polynomial18_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial18) x = eval polynomial19 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial18) polynomial19
    (splitRaw_homogeneous polynomial18 0 1 (by decide) polynomial18_degree)
    polynomial19_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial18_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial18) x = eval polynomial20 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial18) polynomial20
    (splitRaw_homogeneous polynomial18 1 0 (by decide) polynomial18_degree)
    polynomial20_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial18_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial18 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial18
    (summed_exponents_le_five polynomial18_degree (by decide))
    (summed_exponents_le_five polynomial18_degree (by decide))
    (fun z hz => (polynomial18_split_0_1 z).symm ▸ polynomial19_nonnegative z hz)
    (fun z hz => (polynomial18_split_1_0 z).symm ▸ polynomial20_nonnegative z hz) x hx


private noncomputable def polynomial23 : Polynomial := [
  ((0, 0, 0, 0, 5), 147602015365655839704243765248),
  ((0, 0, 0, 1, 4), 611555515275376880230145720320),
  ((0, 0, 0, 2, 3), 1034300091493792537081355960320),
  ((0, 0, 0, 3, 2), 906653482225272383029074984960),
  ((0, 0, 0, 4, 1), 417131685958374539803848867840),
  ((0, 0, 0, 5, 0), 77723842533730194050540109824),
  ((0, 0, 1, 0, 4), 922959607806340289960072970240),
  ((0, 0, 1, 1, 3), 3098513108531087368442420920320),
  ((0, 0, 1, 2, 2), 3987464329718471570986788454400),
  ((0, 0, 1, 3, 1), 2358488640088659113335104471040),
  ((0, 0, 1, 4, 0), 529605696858563233742627799040),
  ((0, 0, 2, 0, 3), 2589121718812239349298747146240),
  ((0, 0, 2, 1, 2), 6756775539811913267019398512640),
  ((0, 0, 2, 2, 1), 6010970741238792442195266764800),
  ((0, 0, 2, 3, 0), 1802462845754969498962792284160),
  ((0, 0, 3, 0, 2), 3986456339009640745959707115520),
  ((0, 0, 3, 1, 1), 7233215209456475100116659732480),
  ((0, 0, 3, 2, 0), 3314831865960474844876033228800),
  ((0, 0, 4, 0, 1), 3229583044918246915537612308480),
  ((0, 0, 4, 1, 0), 3017883650308121221186463989760),
  ((0, 0, 5, 0, 0), 1056890832280161068620823134208),
  ((0, 1, 0, 0, 4), 594565617243440993944322703360),
  ((0, 1, 0, 1, 3), 1976397173105985283259419852800),
  ((0, 1, 0, 2, 2), 2539771079554947595212286853120),
  ((0, 1, 0, 3, 1), 1517023523192160041272103403520),
  ((0, 1, 0, 4, 0), 342082428316085078206877532160),
  ((0, 1, 1, 0, 3), 3173451698783729857432786042880),
  ((0, 1, 1, 1, 2), 8051257583886977360944672276480),
  ((0, 1, 1, 2, 1), 7001351148086142113856408780800),
  ((0, 1, 1, 3, 0), 2042986653421436367320876318720),
  ((0, 1, 2, 0, 2), 7299481696647561924076697026560),
  ((0, 1, 2, 1, 1), 12898505168850970103785130557440),
  ((0, 1, 2, 2, 0), 5744455458780751120025675366400),
  ((0, 1, 3, 0, 1), 8099721350588498446773041233920),
  ((0, 1, 3, 1, 0), 7410936259433358848888447959040),
  ((0, 1, 4, 0, 0), 3425751732123697980902515671040),
  ((0, 2, 0, 0, 3), 999674532841704627873083555840),
  ((0, 2, 0, 1, 2), 2505139866452376912022407741440),
  ((0, 2, 0, 2, 1), 2170362769465947445918275993600),
  ((0, 2, 0, 3, 0), 625143805865798827457128693760),
  ((0, 2, 1, 0, 2), 4363095603676896945653740994560),
  ((0, 2, 1, 1, 1), 7478413297261587759099218493440),
  ((0, 2, 1, 2, 0), 3206741608532537106082719334400),
  ((0, 2, 2, 0, 1), 7360956784997865559639856250880),
  ((0, 2, 2, 1, 0), 6534200210569345807612966338560),
  ((0, 2, 3, 0, 0), 4304456335861965873223911342080),
  ((0, 3, 0, 0, 2), 894121302066428707456050790400),
  ((0, 3, 0, 1, 1), 1502662374180548395269347082240),
  ((0, 3, 0, 2, 0), 622532353630012855652376903680),
  ((0, 3, 1, 0, 1), 2890944254111531812826875166720),
  ((0, 3, 1, 1, 0), 2458425724537958085022281891840),
  ((0, 3, 2, 0, 0), 2598353964118483829444921262080),
  ((0, 4, 0, 0, 1), 432915911850381525911433379840),
  ((0, 4, 0, 1, 0), 350037575840209198600285061120),
  ((0, 4, 1, 0, 0), 751272236889960641036382371840),
  ((0, 5, 0, 0, 0), 85290076403091968831501893632),
  ((1, 0, 0, 0, 4), 485100953722474561939072614400),
  ((1, 0, 0, 1, 3), 1602358527964284588198419496960),
  ((1, 0, 0, 2, 2), 2057206662833772936620786319360),
  ((1, 0, 0, 3, 1), 1236535150893327017251103047680),
  ((1, 0, 0, 4, 0), 279574672135259026361627443200),
  ((1, 0, 1, 0, 3), 2505187785836813577044549959680),
  ((1, 0, 1, 1, 2), 6230493085308027636579964026880),
  ((1, 0, 1, 2, 1), 5327821036622327857011700531200),
  ((1, 0, 1, 3, 0), 1522340307391935490452640235520),
  ((1, 0, 2, 0, 2), 5746185923187108486142555586560),
  ((1, 0, 2, 1, 1), 9964791682344818371596847677440),
  ((1, 0, 2, 2, 0), 4344442079080526648491533926400),
  ((1, 0, 3, 0, 1), 6493517740893668708313905233920),
  ((1, 0, 3, 1, 0), 5857403478833650170269311959040),
  ((1, 0, 4, 0, 0), 2806184255697995526835315671040),
  ((1, 1, 0, 0, 3), 1574531877238206590741548892160),
  ((1, 1, 0, 1, 2), 3903610135900060358310960824320),
  ((1, 1, 0, 2, 1), 3367202246698346498742697328640),
  ((1, 1, 0, 3, 0), 958980269894953151829639168000),
  ((1, 1, 1, 0, 2), 6582160071422765149590986424320),
  ((1, 1, 1, 1, 1), 10983583468327220593485445857280),
  ((1, 1, 1, 2, 0), 4547315634937457254128943104000),
  ((1, 1, 2, 0, 1), 11198046944406816359416867061760),
  ((1, 1, 2, 1, 0), 9687893855532350587203087237120),
  ((1, 1, 3, 0, 0), 6722151168278219251003854684160),
  ((1, 2, 0, 0, 2), 2011256134379639940425564815360),
  ((1, 2, 0, 1, 1), 3308766408609970060962866135040),
  ((1, 2, 0, 2, 0), 1322070189166461197814543155200),
  ((1, 2, 1, 0, 1), 6230635387169381626890954997760),
  ((1, 2, 1, 1, 0), 5062841175584714551637175173120),
  ((1, 2, 2, 0, 0), 5707443636140826055586076426240),
  ((1, 3, 0, 0, 1), 1217082144228239375626592583680),
  ((1, 3, 0, 1, 0), 924616398980067944141999308800),
  ((1, 3, 1, 0, 0), 2025907194964384357217688616960),
  ((1, 4, 0, 0, 0), 267159239830036871289136742400),
  ((2, 0, 0, 0, 3), 632156620519335464320274268160),
  ((2, 0, 0, 1, 2), 1563991243048702299443979878400),
  ((2, 0, 0, 2, 1), 1356831325028509689659848130560),
  ((2, 0, 0, 3, 0), 385596795364646186144319406080),
  ((2, 0, 1, 0, 2), 2472711406552807271013139087360),
  ((2, 0, 1, 1, 1), 4000791751436540938458014679040),
  ((2, 0, 1, 2, 0), 1583396396931462619922117427200),
  ((2, 0, 2, 0, 1), 4218605759157709885454292090880),
  ((2, 0, 2, 1, 0), 3529894164271408639667402178560),
  ((2, 0, 3, 0, 0), 2610644608386815816112359342080),
  ((2, 1, 0, 0, 2), 1541812320042750472198637486080),
  ((2, 1, 0, 1, 1), 2501680287153688253469011476480),
  ((2, 1, 0, 2, 0), 967837133942010308787615825920),
  ((2, 1, 1, 0, 1), 4401423396904455443894459432960),
  ((2, 1, 1, 1, 0), 3353239376327981945600679608320),
  ((2, 1, 2, 0, 0), 4088870383328942407494653706240),
  ((2, 2, 0, 0, 1), 1297510274230330120537301319680),
  ((2, 2, 0, 1, 0), 912529765640085993470411407360),
  ((2, 2, 1, 0, 0), 1947523482000023738191697674240),
  ((2, 3, 0, 0, 0), 316075326865948256328703016960),
  ((3, 0, 0, 0, 2), 410504208179799401975712317440),
  ((3, 0, 0, 1, 1), 667325488575356897268670136320),
  ((3, 0, 0, 2, 0), 254216904315175401692038430720),
  ((3, 0, 1, 0, 1), 1018720229922489111629917061120),
  ((3, 0, 1, 1, 0), 705907686307678944785323786240),
  ((3, 0, 2, 0, 0), 947060856461702464626837422080),
  ((3, 1, 0, 0, 1), 639911978073958520846915993600),
  ((3, 1, 0, 1, 0), 415925738056648524242322718720),
  ((3, 1, 1, 0, 0), 768351785250502815768966594560),
  ((3, 2, 0, 0, 0), 175849752349947288801173831680),
  ((4, 0, 0, 0, 1), 128410640197778747646478909440),
  ((4, 0, 0, 1, 0), 79816272159909596015330590720),
  ((4, 0, 1, 0, 0), 98273785673217194485182627840),
  ((4, 1, 0, 0, 0), 47984874509834631909432360960),
  ((5, 0, 0, 0, 0), 6244380824408088876836454400)
]


private theorem polynomial23_degree : ∀ t ∈ polynomial23, degree t.1 = 5 := by decide +kernel

private theorem polynomial23_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial23 x :=
  eval_nonnegative polynomial23 (by decide +kernel) x hx


private theorem polynomial17_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial17) x = eval polynomial18 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial17) polynomial18
    (splitRaw_homogeneous polynomial17 1 2 (by decide) polynomial17_degree)
    polynomial18_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial17_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial17) x = eval polynomial23 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial17) polynomial23
    (splitRaw_homogeneous polynomial17 2 1 (by decide) polynomial17_degree)
    polynomial23_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial17_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial17 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial17
    (summed_exponents_le_five polynomial17_degree (by decide))
    (summed_exponents_le_five polynomial17_degree (by decide))
    (fun z hz => (polynomial17_split_1_2 z).symm ▸ polynomial18_nonnegative z hz)
    (fun z hz => (polynomial17_split_2_1 z).symm ▸ polynomial23_nonnegative z hz) x hx


private theorem polynomial9_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial9) x = eval polynomial10 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial9) polynomial10
    (splitRaw_homogeneous polynomial9 0 2 (by decide) polynomial9_degree)
    polynomial10_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial9_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial9) x = eval polynomial17 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial9) polynomial17
    (splitRaw_homogeneous polynomial9 2 0 (by decide) polynomial9_degree)
    polynomial17_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial9_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial9 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial9
    (summed_exponents_le_five polynomial9_degree (by decide))
    (summed_exponents_le_five polynomial9_degree (by decide))
    (fun z hz => (polynomial9_split_0_2 z).symm ▸ polynomial10_nonnegative z hz)
    (fun z hz => (polynomial9_split_2_0 z).symm ▸ polynomial17_nonnegative z hz) x hx


private noncomputable def polynomial24 : Polynomial := [
  ((0, 0, 0, 0, 5), 122396893374244925957210112),
  ((0, 0, 0, 1, 4), 561854264453276587083694080),
  ((0, 0, 0, 2, 3), 1007473661712464894744330240),
  ((0, 0, 0, 3, 2), 695409662576895316805550080),
  ((0, 0, 0, 4, 1), 297517260799009615102607360),
  ((0, 0, 0, 5, 0), 75902189974345892627480576),
  ((0, 0, 1, 0, 4), 611984466871224629786050560),
  ((0, 0, 1, 1, 3), 2130377086162294642594283520),
  ((0, 0, 1, 2, 2), 2414760273721109964086312960),
  ((0, 0, 1, 3, 1), 1238403602355889080841011200),
  ((0, 0, 1, 4, 0), 407355162068725136527196160),
  ((0, 0, 2, 0, 3), 1177152945082124577275904000),
  ((0, 0, 2, 1, 2), 2776395757064877130750361600),
  ((0, 0, 2, 2, 1), 2166343964105745753419284480),
  ((0, 0, 2, 3, 0), 885403791235617561551831040),
  ((0, 0, 3, 0, 2), 1083520967761475212683509760),
  ((0, 0, 3, 1, 1), 1751885755538991868553461760),
  ((0, 0, 3, 2, 0), 1010058683099406774493511680),
  ((0, 0, 4, 0, 1), 540098189306853620197621760),
  ((0, 0, 4, 1, 0), 597222182886110234599751680),
  ((0, 0, 5, 0, 0), 144142593130523280961175552),
  ((0, 1, 0, 0, 4), 461593859617380501678981120),
  ((0, 1, 0, 1, 3), 1877719775270849447869808640),
  ((0, 1, 0, 2, 2), 1905473642437864742704906240),
  ((0, 1, 0, 3, 1), 849676950447644728224645120),
  ((0, 1, 0, 4, 0), 150936679466413010421022720),
  ((0, 1, 1, 0, 3), 1729335466818710300975431680),
  ((0, 1, 1, 1, 2), 3899300008693945832749137920),
  ((0, 1, 1, 2, 1), 2331592288936518685965680640),
  ((0, 1, 1, 3, 0), 659725006148106415243264000),
  ((0, 1, 2, 0, 2), 1968509430606754163038617600),
  ((0, 1, 2, 1, 1), 2477268884702315430281216000),
  ((0, 1, 2, 2, 0), 1066482255265062128357212160),
  ((0, 1, 3, 0, 1), 938196341309914616367677440),
  ((0, 1, 3, 1, 0), 834259021172737498121502720),
  ((0, 1, 4, 0, 0), 259933229180216501883371520),
  ((0, 2, 0, 0, 3), 1110652190417726211977379840),
  ((0, 2, 0, 1, 2), 2382039311417998431548866560),
  ((0, 2, 0, 2, 1), 1548631688449245622514483200),
  ((0, 2, 0, 3, 0), 211977307007121166161674240),
  ((0, 2, 1, 0, 2), 2205757965550860845218529280),
  ((0, 2, 1, 1, 1), 2617188681033172706320711680),
  ((0, 2, 1, 2, 0), 673554221611619138823782400),
  ((0, 2, 2, 0, 1), 1202806709495436085318123520),
  ((0, 2, 2, 1, 0), 659003747897916204316098560),
  ((0, 2, 3, 0, 0), 235269973253513814380380160),
  ((0, 3, 0, 0, 2), 1060602554872733467221688320),
  ((0, 3, 0, 1, 1), 1518549607588316443909816320),
  ((0, 3, 0, 2, 0), 319698678233380679749468160),
  ((0, 3, 1, 0, 1), 1301254441083952024340398080),
  ((0, 3, 1, 1, 0), 655704035784669173058109440),
  ((0, 3, 2, 0, 0), 305756890731762675026493440),
  ((0, 4, 0, 0, 1), 554225958783870493167452160),
  ((0, 4, 0, 1, 0), 259772842635223878210682880),
  ((0, 4, 1, 0, 0), 266668008248595871600476160),
  ((0, 5, 0, 0, 0), 70845367311342560423706624),
  ((1, 0, 0, 0, 4), 411463657199432458976624640),
  ((1, 0, 0, 1, 3), 1832513995523971618208481280),
  ((1, 0, 0, 2, 2), 1938265002482211242293329920),
  ((1, 0, 0, 3, 1), 770906640744197128275886080),
  ((1, 0, 0, 4, 0), 28851218175737127910768640),
  ((1, 0, 1, 0, 3), 1552222651477080471314104320),
  ((1, 0, 1, 1, 2), 3627582755001052911925985280),
  ((1, 0, 1, 2, 1), 1830171282255103886119403520),
  ((1, 0, 1, 3, 0), 111896154001948165202247680),
  ((1, 0, 2, 0, 2), 1634790250368179702627041280),
  ((1, 0, 2, 1, 1), 1650184173235021590434938880),
  ((1, 0, 2, 2, 0), 123973628856517873295687680),
  ((1, 0, 3, 0, 1), 533013928769259976418918400),
  ((1, 0, 3, 1, 0), 103714792380353328080486400),
  ((1, 0, 4, 0, 0), 46135058240828939373117440),
  ((1, 1, 0, 0, 3), 2439912672278078594293432320),
  ((1, 1, 0, 1, 2), 5716041489288942022274580480),
  ((1, 1, 0, 2, 1), 3849754507461420765182689280),
  ((1, 1, 0, 3, 0), 302922704553718642282332160),
  ((1, 1, 1, 0, 2), 5037130990377880929613905920),
  ((1, 1, 1, 1, 1), 6228050209054348452948869120),
  ((1, 1, 1, 2, 0), 812896581888702087524515840),
  ((1, 1, 2, 0, 1), 2587738304303794650789969920),
  ((1, 1, 2, 1, 0), 551260043783259738509148160),
  ((1, 1, 3, 0, 0), 116300759117400578719744000),
  ((1, 2, 0, 0, 2), 4037081954721728981253488640),
  ((1, 2, 0, 1, 1), 6157398611453457091883171840),
  ((1, 2, 0, 2, 0), 1252483334818696664186880000),
  ((1, 2, 1, 0, 1), 5257816979270923833174917120),
  ((1, 2, 1, 1, 0), 2388772088133416929051279360),
  ((1, 2, 2, 0, 0), 1015582022044935130017955840),
  ((1, 3, 0, 0, 1), 2990385775762924612721049600),
  ((1, 3, 0, 1, 0), 1503920289403228782801715200),
  ((1, 3, 1, 0, 0), 1478015458368527316360888320),
  ((1, 4, 0, 0, 0), 526645296330382519608279040),
  ((2, 0, 0, 0, 3), 1383510002492647211742003200),
  ((2, 0, 0, 1, 2), 3517757072287596186645299200),
  ((2, 0, 0, 2, 1), 2602534245049982962179768320),
  ((2, 0, 0, 3, 0), 293134191825862561166786560),
  ((2, 0, 1, 0, 2), 3044338485745007720314961920),
  ((2, 0, 1, 1, 1), 4261104942213235545651281920),
  ((2, 0, 1, 2, 0), 764310515730640123839119360),
  ((2, 0, 2, 0, 1), 1737075024222663024983408640),
  ((2, 0, 2, 1, 0), 538822599014323429331435520),
  ((2, 0, 3, 0, 0), 104856083218705129385492480),
  ((2, 1, 0, 0, 2), 5017690006239240076761497600),
  ((2, 1, 0, 1, 1), 8243632190109584331060019200),
  ((2, 1, 0, 2, 0), 2091828691467370384263741440),
  ((2, 1, 1, 0, 1), 7142278191271399232351764480),
  ((2, 1, 1, 1, 0), 3937961774302976849205002240),
  ((2, 1, 2, 0, 0), 1698584685014013330094817280),
  ((2, 2, 0, 0, 1), 5836245219086795498669998080),
  ((2, 2, 0, 1, 0), 3445921533992480094279434240),
  ((2, 2, 1, 0, 0), 3344124577722555254618193920),
  ((2, 3, 0, 0, 0), 1547002549950865239242178560),
  ((3, 0, 0, 0, 2), 2014734784549431833515786240),
  ((3, 0, 0, 1, 1), 3498648113398562067358679040),
  ((3, 0, 0, 2, 0), 1049025331050909361284055040),
  ((3, 0, 1, 0, 1), 3078832182187217807789260800),
  ((3, 0, 1, 1, 0), 1984184627040872136127283200),
  ((3, 0, 2, 0, 0), 878030807218498396561080320),
  ((3, 1, 0, 0, 1), 4813598669277073516118671360),
  ((3, 1, 0, 1, 0), 3200786380357057515911905280),
  ((3, 1, 1, 0, 0), 3101815936123733329471078400),
  ((3, 2, 0, 0, 0), 2081144348055498285771653120),
  ((4, 0, 0, 0, 1), 1427183323486060176327311360),
  ((4, 0, 0, 1, 0), 1027785365062087321562644480),
  ((4, 0, 1, 0, 0), 997831058150679794952437760),
  ((4, 1, 0, 0, 0), 1302370111552592565470494720),
  ((5, 0, 0, 0, 0), 309400110226338056553627648)
]


private theorem polynomial24_degree : ∀ t ∈ polynomial24, degree t.1 = 5 := by decide +kernel

private theorem polynomial24_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial24 x :=
  eval_nonnegative polynomial24 (by decide +kernel) x hx


private theorem polynomial8_split_2_4 (x : Point) :
    eval (splitRaw 2 4 polynomial8) x = eval polynomial9 x :=
  eval_eq_of_pack (splitRaw 2 4 polynomial8) polynomial9
    (splitRaw_homogeneous polynomial8 2 4 (by decide) polynomial8_degree)
    polynomial9_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial8_split_4_2 (x : Point) :
    eval (splitRaw 4 2 polynomial8) x = eval polynomial24 x :=
  eval_eq_of_pack (splitRaw 4 2 polynomial8) polynomial24
    (splitRaw_homogeneous polynomial8 4 2 (by decide) polynomial8_degree)
    polynomial24_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial8_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial8 x := by
  exact splitRaw_nonnegative 2 4 (by decide) polynomial8
    (summed_exponents_le_five polynomial8_degree (by decide))
    (summed_exponents_le_five polynomial8_degree (by decide))
    (fun z hz => (polynomial8_split_2_4 z).symm ▸ polynomial9_nonnegative z hz)
    (fun z hz => (polynomial8_split_4_2 z).symm ▸ polynomial24_nonnegative z hz) x hx


private noncomputable def polynomial25 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 15991376938604017011916800),
  ((0, 0, 0, 2, 3), 32497668654001382364282880),
  ((0, 0, 0, 3, 2), 33174818049628402079498240),
  ((0, 0, 0, 4, 1), 20532651460306975095521280),
  ((0, 0, 0, 5, 0), 4660753841439589101731840),
  ((0, 0, 1, 0, 4), 17557945764164893346365440),
  ((0, 0, 1, 1, 3), 63017422885574270066360320),
  ((0, 0, 1, 2, 2), 87842618740901344245186560),
  ((0, 0, 1, 3, 1), 70779854081957165719879680),
  ((0, 0, 1, 4, 0), 20099958457954341843107840),
  ((0, 0, 2, 0, 3), 31483551928514527960760320),
  ((0, 0, 2, 1, 2), 73917450411142083027927040),
  ((0, 0, 2, 2, 1), 82913835265757607362560000),
  ((0, 0, 2, 3, 0), 30740841267768556613795840),
  ((0, 0, 3, 0, 2), 21731551955527978650173440),
  ((0, 0, 3, 1, 1), 40442193963565293523435520),
  ((0, 0, 3, 2, 0), 20586272346059307587993600),
  ((0, 0, 4, 0, 1), 9297414399969050471956480),
  ((0, 0, 4, 1, 0), 7557151137656820885094400),
  ((0, 0, 5, 0, 0), 2371943436698309144608768),
  ((0, 1, 0, 0, 4), 14424808113043140677468160),
  ((0, 1, 0, 1, 3), 66973251730431259390771200),
  ((0, 1, 0, 2, 2), 111206289556869068231802880),
  ((0, 1, 0, 3, 1), 93481357600498635044290560),
  ((0, 1, 0, 4, 0), 26507579956441549174210560),
  ((0, 1, 1, 0, 3), 58678742977214045245931520),
  ((0, 1, 1, 1, 2), 170514183693003614029086720),
  ((0, 1, 1, 2, 1), 210381533225891622698352640),
  ((0, 1, 1, 3, 0), 79365389704781942552002560),
  ((0, 1, 2, 0, 2), 59546051326183273209528320),
  ((0, 1, 2, 1, 1), 132682012802767515088322560),
  ((0, 1, 2, 2, 0), 72251875678986860022988800),
  ((0, 1, 3, 0, 1), 26552404701488897757020160),
  ((0, 1, 3, 1, 0), 23053761683835499409571840),
  ((0, 1, 4, 0, 0), 4716771233325406575656960),
  ((0, 2, 0, 0, 3), 34707880950553944124293120),
  ((0, 2, 0, 1, 2), 115141226968357931518525440),
  ((0, 2, 0, 2, 1), 142940025698992655853158400),
  ((0, 2, 0, 3, 0), 53045894691164772777328640),
  ((0, 2, 1, 0, 2), 74438728481812450985902080),
  ((0, 2, 1, 1, 1), 178882125455207310641070080),
  ((0, 2, 1, 2, 0), 97921800185400037799362560),
  ((0, 2, 2, 0, 1), 48394740264038925703577600),
  ((0, 2, 2, 1, 0), 46043346477147948182405120),
  ((0, 2, 3, 0, 0), 6624290843972536442552320),
  ((0, 3, 0, 0, 2), 33143829839772920850677760),
  ((0, 3, 0, 1, 1), 79868607586068617924444160),
  ((0, 3, 0, 2, 0), 42943719393854969788497920),
  ((0, 3, 1, 0, 1), 47454675237134888872181760),
  ((0, 3, 1, 1, 0), 46435507779765650524733440),
  ((0, 3, 2, 0, 0), 9990583694793146242170880),
  ((0, 4, 0, 0, 1), 17319561211995952911482880),
  ((0, 4, 0, 1, 0), 16888613361160203324620800),
  ((0, 4, 1, 0, 0), 8117901332350746194083840),
  ((0, 5, 0, 0, 0), 2213917728479455013240832),
  ((1, 0, 0, 0, 4), 12858239287482264343019520),
  ((1, 0, 0, 1, 3), 68951166152859754052976640),
  ((1, 0, 0, 2, 2), 122888124964852930225111040),
  ((1, 0, 0, 3, 1), 104832109359769369706496000),
  ((1, 0, 0, 4, 0), 29711390705685152839761920),
  ((1, 0, 1, 0, 3), 57266062360124113069015040),
  ((1, 0, 1, 1, 2), 187357390203082937498337280),
  ((1, 0, 1, 2, 1), 240736784695469186167603200),
  ((1, 0, 1, 3, 0), 91632675859956970375086080),
  ((1, 0, 2, 0, 2), 60570781327569101321666560),
  ((1, 0, 2, 1, 1), 151300852653731171312599040),
  ((1, 0, 2, 2, 0), 85904130814299088135127040),
  ((1, 0, 3, 0, 1), 24090832523256160258621440),
  ((1, 0, 3, 1, 0), 24310127442068681911173120),
  ((1, 0, 4, 0, 0), 901600567991785247211520),
  ((1, 1, 0, 0, 3), 76247271008689956071669760),
  ((1, 1, 0, 1, 2), 271173719208011186506301440),
  ((1, 1, 0, 2, 1), 339785950728810875175567360),
  ((1, 1, 0, 3, 0), 126105854362208573377740800),
  ((1, 1, 1, 0, 2), 178626296540279438196080640),
  ((1, 1, 1, 1, 1), 449218768447339693730693120),
  ((1, 1, 1, 2, 0), 249871846115436691823001600),
  ((1, 1, 2, 0, 1), 120304828358169398911959040),
  ((1, 1, 2, 1, 0), 126296799093947763869614080),
  ((1, 1, 3, 0, 0), 9466334517303707571322880),
  ((1, 2, 0, 0, 2), 126158811085054030664171520),
  ((1, 2, 0, 1, 1), 308541474181516389997608960),
  ((1, 2, 0, 2, 0), 167294321687739217477632000),
  ((1, 2, 1, 0, 1), 192418706607920534121349120),
  ((1, 2, 1, 1, 0), 199680867951919059079004160),
  ((1, 2, 2, 0, 0), 39140104213084270755840000),
  ((1, 3, 0, 0, 1), 93449555492591394147532800),
  ((1, 3, 0, 1, 0), 95068607432260235800084480),
  ((1, 3, 1, 0, 0), 46997509043850899462553600),
  ((1, 4, 0, 0, 0), 16457665510324453737758720),
  ((2, 0, 0, 0, 3), 43234687577895225366937600),
  ((2, 0, 0, 1, 2), 159292724392597455246458880),
  ((2, 0, 0, 2, 1), 198694426933935539581091840),
  ((2, 0, 0, 3, 0), 73333938091943494019973120),
  ((2, 0, 1, 0, 2), 109929908508987380832665600),
  ((2, 0, 1, 1, 1), 278857538760895410334597120),
  ((2, 0, 1, 2, 0), 155128148130736887646126080),
  ((2, 0, 2, 0, 1), 81329195157811967568117760),
  ((2, 0, 2, 1, 0), 88522448891996190046945280),
  ((2, 0, 3, 0, 0), 9160443494558205036462080),
  ((2, 1, 0, 0, 2), 156802812694976252398796800),
  ((2, 1, 0, 1, 1), 382440250317339073466859520),
  ((2, 1, 0, 2, 0), 207193887894663679212257280),
  ((2, 1, 1, 0, 1), 257613505940924510345625600),
  ((2, 1, 1, 1, 0), 272969481480409755303280640),
  ((2, 1, 2, 0, 0), 65369646608355324508241920),
  ((2, 2, 0, 0, 1), 182382663096462359333437440),
  ((2, 2, 0, 1, 0), 188744972863332661812264960),
  ((2, 2, 1, 0, 0), 107685047937265002946232320),
  ((2, 3, 0, 0, 0), 48343829685964538726318080),
  ((3, 0, 0, 0, 2), 62960462017169744797368320),
  ((3, 0, 0, 1, 1), 152159419735048505817825280),
  ((3, 0, 0, 2, 0), 82057896621445713735188480),
  ((3, 0, 1, 0, 1), 109332753543705064604958720),
  ((3, 0, 1, 1, 0), 116449380735014226257510400),
  ((3, 0, 2, 0, 0), 32782041595340917540126720),
  ((3, 1, 0, 0, 1), 150424958414908547378708480),
  ((3, 1, 0, 1, 0), 156610611179491309031260160),
  ((3, 1, 1, 0, 0), 100024574386158047372247040),
  ((3, 2, 0, 0, 0), 65035760876734321430364160),
  ((4, 0, 0, 0, 1), 44599478858939380510228480),
  ((4, 0, 0, 1, 0), 46471623040902350923366400),
  ((4, 0, 1, 0, 0), 32118292658190228798832640),
  ((4, 1, 0, 0, 0), 40699065986018517670952960),
  ((5, 0, 0, 0, 0), 9668753444573064267300864)
]


private theorem polynomial25_degree : ∀ t ∈ polynomial25, degree t.1 = 5 := by decide +kernel

private theorem polynomial25_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial25 x :=
  eval_nonnegative polynomial25 (by decide +kernel) x hx


private theorem polynomial7_split_2_3 (x : Point) :
    eval (splitRaw 2 3 polynomial7) x = eval polynomial8 x :=
  eval_eq_of_pack (splitRaw 2 3 polynomial7) polynomial8
    (splitRaw_homogeneous polynomial7 2 3 (by decide) polynomial7_degree)
    polynomial8_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial7_split_3_2 (x : Point) :
    eval (splitRaw 3 2 polynomial7) x = eval polynomial25 x :=
  eval_eq_of_pack (splitRaw 3 2 polynomial7) polynomial25
    (splitRaw_homogeneous polynomial7 3 2 (by decide) polynomial7_degree)
    polynomial25_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial7_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial7 x := by
  exact splitRaw_nonnegative 2 3 (by decide) polynomial7
    (summed_exponents_le_five polynomial7_degree (by decide))
    (summed_exponents_le_five polynomial7_degree (by decide))
    (fun z hz => (polynomial7_split_2_3 z).symm ▸ polynomial8_nonnegative z hz)
    (fun z hz => (polynomial7_split_3_2 z).symm ▸ polynomial25_nonnegative z hz) x hx


private theorem polynomial5_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial5) x = eval polynomial6 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial5) polynomial6
    (splitRaw_homogeneous polynomial5 1 2 (by decide) polynomial5_degree)
    polynomial6_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial5_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial5) x = eval polynomial7 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial5) polynomial7
    (splitRaw_homogeneous polynomial5 2 1 (by decide) polynomial5_degree)
    polynomial7_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial5_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial5 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial5
    (summed_exponents_le_five polynomial5_degree (by decide))
    (summed_exponents_le_five polynomial5_degree (by decide))
    (fun z hz => (polynomial5_split_1_2 z).symm ▸ polynomial6_nonnegative z hz)
    (fun z hz => (polynomial5_split_2_1 z).symm ▸ polynomial7_nonnegative z hz) x hx


private theorem polynomial3_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial3) x = eval polynomial4 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial3) polynomial4
    (splitRaw_homogeneous polynomial3 0 2 (by decide) polynomial3_degree)
    polynomial4_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial3_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial3) x = eval polynomial5 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial3) polynomial5
    (splitRaw_homogeneous polynomial3 2 0 (by decide) polynomial3_degree)
    polynomial5_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial3_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial3 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial3
    (summed_exponents_le_five polynomial3_degree (by decide))
    (summed_exponents_le_five polynomial3_degree (by decide))
    (fun z hz => (polynomial3_split_0_2 z).symm ▸ polynomial4_nonnegative z hz)
    (fun z hz => (polynomial3_split_2_0 z).symm ▸ polynomial5_nonnegative z hz) x hx


private noncomputable def polynomial26 : Polynomial := [
  ((0, 0, 0, 0, 5), 116726773618931699712),
  ((0, 0, 0, 1, 4), 488018095050171417600),
  ((0, 0, 0, 2, 3), 991750142028850780160),
  ((0, 0, 0, 3, 2), 1012415101612194887680),
  ((0, 0, 0, 4, 1), 626606795053313448960),
  ((0, 0, 0, 5, 0), 142234919477526522880),
  ((0, 0, 1, 0, 4), 583633868094658498560),
  ((0, 0, 1, 1, 3), 1862777968235649884160),
  ((0, 0, 1, 2, 2), 2324242655423507148800),
  ((0, 0, 1, 3, 1), 1813632273031202119680),
  ((0, 0, 1, 4, 0), 515629507712119695360),
  ((0, 0, 2, 0, 3), 988678912259245424640),
  ((0, 0, 2, 1, 2), 1337395655207768596480),
  ((0, 0, 2, 2, 1), 920780192051064627200),
  ((0, 0, 2, 3, 0), 267676874445659873280),
  ((0, 0, 3, 0, 2), 631501264399102279680),
  ((0, 0, 3, 1, 1), 84698127227068579840),
  ((0, 0, 3, 2, 0), -293211467397827379200),
  ((0, 0, 4, 0, 1), 1094035737622239150080),
  ((0, 0, 4, 1, 0), 699714887156558315520),
  ((0, 0, 5, 0, 0), 984306291006655496192),
  ((0, 1, 0, 0, 4), 392402322005684336640),
  ((0, 1, 0, 1, 3), 2104222599879753236480),
  ((0, 1, 0, 2, 2), 3750247954249662177280),
  ((0, 1, 0, 3, 1), 3199222087395305472000),
  ((0, 1, 0, 4, 0), 906719687063145533440),
  ((0, 1, 1, 0, 3), 1391020464092665774080),
  ((0, 1, 1, 1, 2), 3934891677138061967360),
  ((0, 1, 1, 2, 1), 5095741006824654028800),
  ((0, 1, 1, 3, 0), 1965935940465494671360),
  ((0, 1, 2, 0, 2), -291245426362199080960),
  ((0, 1, 2, 1, 1), -1319805910877806100480),
  ((0, 1, 2, 2, 0), -851781850232988057600),
  ((0, 1, 3, 0, 1), -1093606274344067399680),
  ((0, 1, 3, 1, 0), -1886033161646790737920),
  ((0, 1, 4, 0, 0), 305394036690877480960),
  ((0, 2, 0, 0, 3), 1230123543903348776960),
  ((0, 2, 0, 1, 2), 4189406252860078653440),
  ((0, 2, 0, 2, 1), 5077549635143374684160),
  ((0, 2, 0, 3, 0), 1832037591849763225600),
  ((0, 2, 1, 0, 2), 1538849469359831613440),
  ((0, 2, 1, 1, 1), 3622303430006255288320),
  ((0, 2, 1, 2, 0), 1878350554609042636800),
  ((0, 2, 2, 0, 1), 1133061781174423060480),
  ((0, 2, 2, 1, 0), 488099258860338053120),
  ((0, 2, 3, 0, 0), 2879216092913530961920),
  ((0, 3, 0, 0, 2), 845640237219965419520),
  ((0, 3, 0, 1, 1), 1886252806308794859520),
  ((0, 3, 0, 2, 0), 902958087183035760640),
  ((0, 3, 1, 0, 1), 107698488165306859520),
  ((0, 3, 1, 1, 0), -290872112417416478720),
  ((0, 3, 2, 0, 0), 1046304367602104401920),
  ((0, 4, 0, 0, 1), 124410787975758725120),
  ((0, 4, 0, 1, 0), -36667438489922109440),
  ((0, 4, 1, 0, 0), 476304694681277890560),
  ((0, 5, 0, 0, 0), 30829648349983244288),
  ((1, 0, 0, 0, 4), 296786548961197255680),
  ((1, 0, 0, 1, 3), 2224944915701804912640),
  ((1, 0, 0, 2, 2), 4463250603662739691520),
  ((1, 0, 0, 3, 1), 3892016994577357148160),
  ((1, 0, 0, 4, 0), 1102264776738658452480),
  ((1, 0, 1, 0, 3), 1097851783879753236480),
  ((1, 0, 1, 1, 2), 4564941860499324354560),
  ((1, 0, 1, 2, 1), 6722831318185916416000),
  ((1, 0, 1, 3, 0), 2681227036252582133760),
  ((1, 0, 2, 0, 2), -1384120036141952040960),
  ((1, 0, 2, 1, 1), -2106756057157312020480),
  ((1, 0, 2, 2, 0), -837855574252741017600),
  ((1, 0, 3, 0, 1), -3828480886760579399680),
  ((1, 0, 3, 1, 0), -4228479516783302737920),
  ((1, 0, 4, 0, 0), -2002674672480322519040),
  ((1, 1, 0, 0, 3), 3173449223593785016320),
  ((1, 1, 0, 1, 2), 11944416737081419694080),
  ((1, 1, 0, 2, 1), 14657024525648011755520),
  ((1, 1, 0, 3, 0), 5325017991486613913600),
  ((1, 1, 1, 0, 2), 5526816857720157306880),
  ((1, 1, 1, 1, 1), 14727645452573498736640),
  ((1, 1, 1, 2, 0), 8238828815098579353600),
  ((1, 1, 2, 0, 1), 716350223659310120960),
  ((1, 1, 2, 1, 0), 483837070231140106240),
  ((1, 1, 3, 0, 0), -410032029417738076160),
  ((1, 2, 0, 0, 2), 5187477495160143298560),
  ((1, 2, 0, 1, 1), 12191554259206878658560),
  ((1, 2, 0, 2, 0), 6326636482489354321920),
  ((1, 2, 1, 0, 1), 3195393872366384578560),
  ((1, 2, 1, 1, 0), 2982899673178214563840),
  ((1, 2, 2, 0, 0), -2906230851420886794240),
  ((1, 3, 0, 0, 1), 2276197470046522900480),
  ((1, 3, 0, 1, 0), 1950118532823799562240),
  ((1, 3, 1, 0, 0), -783137691239688437760),
  ((1, 4, 0, 0, 0), -358823891421283778560),
  ((2, 0, 0, 0, 3), 2150271177707918346240),
  ((2, 0, 0, 1, 2), 8152988041953787361280),
  ((2, 0, 0, 2, 1), 9805122095597083392000),
  ((2, 0, 0, 3, 0), 3526425031094332794880),
  ((2, 0, 1, 0, 2), 4991928417180709847040),
  ((2, 0, 1, 1, 1), 12734344430928011755520),
  ((2, 0, 1, 2, 0), 7036048223709920870400),
  ((2, 0, 2, 0, 1), 2327812199969902100480),
  ((2, 0, 2, 1, 0), 2581859828055817093120),
  ((2, 0, 3, 0, 0), -414072408277125038080),
  ((2, 1, 0, 0, 2), 8396277434840774492160),
  ((2, 1, 0, 1, 1), 19484756058568141045760),
  ((2, 1, 0, 2, 0), 10194749062169985515520),
  ((2, 1, 1, 0, 1), 10440350419206878658560),
  ((2, 1, 1, 1, 0), 10917109636978708643840),
  ((2, 1, 2, 0, 0), -1019929445245654794240),
  ((2, 2, 0, 0, 1), 7912376398490031390720),
  ((2, 2, 0, 1, 0), 7760364445135946383360),
  ((2, 2, 1, 0, 0), 2250964894275699343360),
  ((2, 3, 0, 0, 0), 648980329189176442880),
  ((3, 0, 0, 0, 2), 3852445686537950668800),
  ((3, 0, 0, 1, 1), 8786885272944765358080),
  ((3, 0, 0, 2, 0), 4579325310581021009920),
  ((3, 0, 1, 0, 1), 6125731679042713681920),
  ((3, 0, 1, 1, 0), 6427834143419990343680),
  ((3, 0, 2, 0, 0), 982350448644864081920),
  ((3, 1, 0, 0, 1), 8289719478780441722880),
  ((3, 1, 0, 1, 0), 8331039125877718384640),
  ((3, 1, 1, 0, 0), 4888254398090630922240),
  ((3, 2, 0, 0, 0), 2485446846142592122880),
  ((4, 0, 0, 0, 1), 2737718268170623349760),
  ((4, 0, 0, 1, 0), 2765463900904942515200),
  ((4, 0, 1, 0, 0), 2047928339549429596160),
  ((4, 1, 0, 0, 0), 2103419605018067927040),
  ((5, 0, 0, 0, 0), 564191033274716169216)
]


private theorem polynomial26_degree : ∀ t ∈ polynomial26, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial27 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 15616579041605485363200),
  ((0, 0, 0, 2, 3), 31736004544923224965120),
  ((0, 0, 0, 3, 2), 32397283251590236405760),
  ((0, 0, 0, 4, 1), 20051417441706030366720),
  ((0, 0, 0, 5, 0), 4551517423280848732160),
  ((0, 0, 1, 0, 4), 14086726672893692067840),
  ((0, 0, 1, 1, 3), 65403566142999276748800),
  ((0, 0, 1, 2, 2), 108599892145379949445120),
  ((0, 0, 1, 3, 1), 91290388281736948285440),
  ((0, 0, 1, 4, 0), 25886308551212450365440),
  ((0, 0, 2, 0, 3), 33894414990775336058880),
  ((0, 0, 2, 1, 2), 112442604461287042498560),
  ((0, 0, 2, 2, 1), 139589868846672515481600),
  ((0, 0, 2, 3, 0), 51802631534340598415360),
  ((0, 0, 3, 0, 2), 32367021327903243018240),
  ((0, 0, 3, 1, 1), 77996687095770134691840),
  ((0, 0, 3, 2, 0), 41937225970561493934080),
  ((0, 0, 4, 0, 1), 16913633996089797765120),
  ((0, 0, 4, 1, 0), 16492786485508011059200),
  ((0, 0, 5, 0, 0), 2162029031718217786368),
  ((0, 1, 0, 0, 4), 12556874304181898772480),
  ((0, 1, 0, 1, 3), 67335123196152103567360),
  ((0, 1, 0, 2, 2), 120007934535989189672960),
  ((0, 1, 0, 3, 1), 102375106796649775104000),
  ((0, 1, 0, 4, 0), 29015029986020657070080),
  ((0, 1, 1, 0, 3), 73031515002983212646400),
  ((0, 1, 1, 1, 2), 254068934627511706583040),
  ((0, 1, 1, 2, 1), 316044248519562652549120),
  ((0, 1, 1, 3, 0), 116655262911233737359360),
  ((0, 1, 2, 0, 2), 109054790929589861744640),
  ((0, 1, 2, 1, 1), 263140764802110669455360),
  ((0, 1, 2, 2, 0), 140654368216284614492160),
  ((0, 1, 3, 0, 1), 73411255389210252410880),
  ((0, 1, 3, 1, 0), 71383810685763105587200),
  ((0, 1, 4, 0, 0), 11734213130272366919680),
  ((0, 2, 0, 0, 3), 39363953404907160862720),
  ((0, 2, 0, 1, 2), 134061000091522516910080),
  ((0, 2, 0, 2, 1), 162481588324587989893120),
  ((0, 2, 0, 3, 0), 58625202939192423219200),
  ((0, 2, 1, 0, 2), 107621231432319598592000),
  ((0, 2, 1, 1, 1), 253021723027410143150080),
  ((0, 2, 1, 2, 0), 131279792593574351339520),
  ((0, 2, 2, 0, 1), 97926656416246712238080),
  ((0, 2, 2, 1, 0), 89850907017395992002560),
  ((0, 2, 3, 0, 0), 18837587927643742535680),
  ((0, 3, 0, 0, 2), 27060487591038893424640),
  ((0, 3, 0, 1, 1), 60360089801881435504640),
  ((0, 3, 0, 2, 0), 28894658789857144340480),
  ((0, 3, 1, 0, 1), 38142335331389276160000),
  ((0, 3, 1, 1, 0), 26547942726502129336320),
  ((0, 3, 2, 0, 0), 7297176044412739256320),
  ((0, 4, 0, 0, 1), 3981145215224279203840),
  ((0, 4, 0, 1, 0), -1173358031677507502080),
  ((0, 4, 1, 0, 0), 1879692852159905792000),
  ((0, 5, 0, 0, 0), 986548747199463817216),
  ((1, 0, 0, 0, 4), 9497169566758312181760),
  ((1, 0, 0, 1, 3), 71198237302457757204480),
  ((1, 0, 0, 2, 2), 142824019317207670128640),
  ((1, 0, 0, 3, 1), 124544543826475428741120),
  ((1, 0, 0, 4, 0), 35272472855637070479360),
  ((1, 0, 1, 0, 3), 86374306228729438863360),
  ((1, 0, 1, 1, 2), 333934687110510385233920),
  ((1, 0, 1, 2, 1), 421329208150081331200000),
  ((1, 0, 1, 3, 0), 155745233575059963576320),
  ((1, 0, 2, 0, 2), 161256590862666557276160),
  ((1, 0, 2, 1, 1), 397780708988264060518400),
  ((1, 0, 2, 2, 0), 215777734439281310023680),
  ((1, 0, 3, 0, 1), 120620846491959436984320),
  ((1, 0, 3, 1, 0), 125122392692832290160640),
  ((1, 0, 4, 0, 0), 22257800762942637762560),
  ((1, 1, 0, 0, 3), 101550375155001120522240),
  ((1, 1, 0, 1, 2), 382221335586605430210560),
  ((1, 1, 0, 2, 1), 469024784820736376176640),
  ((1, 1, 0, 3, 0), 170400575727571645235200),
  ((1, 1, 1, 0, 2), 357109947638427300659200),
  ((1, 1, 1, 1, 1), 859154521115356493250560),
  ((1, 1, 1, 2, 0), 458053231031016806154240),
  ((1, 1, 2, 0, 1), 371729675987315140853760),
  ((1, 1, 2, 1, 0), 378489389774573700382720),
  ((1, 1, 3, 0, 0), 82514202777740467240960),
  ((1, 2, 0, 0, 2), 165999279845124585553920),
  ((1, 2, 0, 1, 1), 390129736294620117073920),
  ((1, 2, 0, 2, 0), 202452367439659338301440),
  ((1, 2, 1, 0, 1), 304322346709543157760000),
  ((1, 2, 1, 1, 0), 296058057015201717288960),
  ((1, 2, 2, 0, 0), 72416315804466306088960),
  ((1, 3, 0, 0, 1), 72838319041488732815360),
  ((1, 3, 0, 1, 0), 62403793050361585991680),
  ((1, 3, 1, 0, 0), 8237167474218631168000),
  ((1, 4, 0, 0, 0), -11482364525481080913920),
  ((2, 0, 0, 0, 3), 68808677686653387079680),
  ((2, 0, 0, 1, 2), 260895617342521195560960),
  ((2, 0, 0, 2, 1), 313763907059106668544000),
  ((2, 0, 0, 3, 0), 112845600995018649436160),
  ((2, 0, 1, 0, 2), 264788247628712989655040),
  ((2, 0, 1, 1, 1), 625520003996196925276160),
  ((2, 0, 1, 2, 0), 332384386487247742402560),
  ((2, 0, 2, 0, 1), 297050534768974265958400),
  ((2, 0, 2, 1, 0), 307665165309963545722880),
  ((2, 0, 3, 0, 0), 81849837230804825907200),
  ((2, 1, 0, 0, 2), 268680877914904783749120),
  ((2, 1, 0, 1, 1), 623512193874180513464320),
  ((2, 1, 0, 2, 0), 326231969989439536496640),
  ((2, 1, 1, 0, 1), 564952141688771261235200),
  ((2, 1, 1, 1, 0), 574563632233789820764160),
  ((2, 1, 2, 0, 0), 210122811033077164277760),
  ((2, 2, 0, 0, 1), 253196044751681004503040),
  ((2, 2, 0, 1, 0), 248331662244350284267520),
  ((2, 2, 1, 0, 0), 155316886923255611392000),
  ((2, 3, 0, 0, 0), 20767370534053646172160),
  ((3, 0, 0, 0, 2), 123278261969214421401600),
  ((3, 0, 0, 1, 1), 281180328734232491458560),
  ((3, 0, 0, 2, 0), 146538409938592672317440),
  ((3, 0, 1, 0, 1), 273225676027603313295360),
  ((3, 0, 1, 1, 0), 279835035952636166471680),
  ((3, 0, 2, 0, 0), 118527793116717953269760),
  ((3, 1, 0, 0, 1), 265271023320974135132160),
  ((3, 1, 0, 1, 0), 266593252028086988308480),
  ((3, 1, 1, 0, 0), 212830925090606442086400),
  ((3, 2, 0, 0, 0), 79534299076562947932160),
  ((4, 0, 0, 0, 1), 87606984581459947192320),
  ((4, 0, 0, 1, 0), 88494844828958160486400),
  ((4, 0, 1, 0, 0), 77902136094768167075840),
  ((4, 1, 0, 0, 0), 67309427360578173665280),
  ((5, 0, 0, 0, 0), 18054113064790917414912)
]


private theorem polynomial27_degree : ∀ t ∈ polynomial27, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial28 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 499730529331375531622400),
  ((0, 0, 0, 2, 3), 1015552145437543198883840),
  ((0, 0, 0, 3, 2), 1036713064050887564984320),
  ((0, 0, 0, 4, 1), 641645358134592971735040),
  ((0, 0, 0, 5, 0), 145648557544987159429120),
  ((0, 0, 1, 0, 4), 450775253532598146170880),
  ((0, 0, 1, 1, 3), 2092914116575976855961600),
  ((0, 0, 1, 2, 2), 3475196548652158382243840),
  ((0, 0, 1, 3, 1), 2921292425015582345134080),
  ((0, 0, 1, 4, 0), 828361873638798411694080),
  ((0, 0, 2, 0, 3), 1084621279704810753884160),
  ((0, 0, 2, 1, 2), 3598163342761185359953920),
  ((0, 0, 2, 2, 1), 4466875803093520495411200),
  ((0, 0, 2, 3, 0), 1657684209098899149291520),
  ((0, 0, 3, 0, 2), 1035744682492903776583680),
  ((0, 0, 3, 1, 1), 2495893987064644310138880),
  ((0, 0, 3, 2, 0), 1341991231057967805890560),
  ((0, 0, 4, 0, 1), 541236287874873528483840),
  ((0, 0, 4, 1, 0), 527769167536256353894400),
  ((0, 0, 5, 0, 0), 69184929014982969163776),
  ((0, 1, 0, 0, 4), 352864701935043375267840),
  ((0, 1, 0, 1, 3), 2216533767977757772349440),
  ((0, 1, 0, 2, 2), 4205311261651149756825600),
  ((0, 1, 0, 3, 1), 3630714409970003261521920),
  ((0, 1, 0, 4, 0), 1028600045466523640791040),
  ((0, 1, 1, 0, 3), 2550493139707402424156160),
  ((0, 1, 1, 1, 2), 9408057947808353469071360),
  ((0, 1, 1, 2, 1), 11797975306714303739985920),
  ((0, 1, 1, 3, 0), 4358407943780699214970880),
  ((0, 1, 2, 0, 2), 4324982108676102704332800),
  ((0, 1, 2, 1, 1), 10574743580645995679580160),
  ((0, 1, 2, 2, 0), 5702913642489054792253440),
  ((0, 1, 3, 0, 1), 3104513630098715030323200),
  ((0, 1, 3, 1, 0), 3144099254057526331965440),
  ((0, 1, 4, 0, 0), 543872222291440074915840),
  ((0, 2, 0, 0, 3), 1677784049972493347717120),
  ((0, 2, 0, 1, 2), 6217423624165193141452800),
  ((0, 2, 0, 2, 1), 7562162241635448276910080),
  ((0, 2, 0, 3, 0), 2734971037294261743124480),
  ((0, 2, 1, 0, 2), 5836155413595679111249920),
  ((0, 2, 1, 1, 1), 13901569985111708493414400),
  ((0, 2, 1, 2, 0), 7373739280894711199170560),
  ((0, 2, 2, 0, 1), 6133654937380288952401920),
  ((0, 2, 2, 1, 0), 6208043696815465904865280),
  ((0, 2, 3, 0, 0), 1465613023489512285470720),
  ((0, 3, 0, 0, 2), 2340075629281130736517120),
  ((0, 3, 0, 1, 1), 5420729394819658230005760),
  ((0, 3, 0, 2, 0), 2816469624630194765824000),
  ((0, 3, 1, 0, 1), 4722569999029228033802240),
  ((0, 3, 1, 1, 0), 4708018671712519335444480),
  ((0, 3, 2, 0, 0), 1633456383994696651571200),
  ((0, 4, 0, 0, 1), 1365787033821656197693440),
  ((0, 4, 0, 1, 0), 1329300388240159023104000),
  ((0, 4, 1, 0, 0), 912333616870017515028480),
  ((0, 5, 0, 0, 0), 175169394257704068087808),
  ((1, 0, 0, 0, 4), 303909426136265989816320),
  ((1, 0, 0, 1, 3), 2278343593678648230543360),
  ((1, 0, 0, 2, 2), 4570368618150645444116480),
  ((1, 0, 0, 3, 1), 3985425402447213719715840),
  ((1, 0, 0, 4, 0), 1128719131380386255339520),
  ((1, 0, 1, 0, 3), 2763977799319342043627520),
  ((1, 0, 1, 1, 2), 10685909987536332327485440),
  ((1, 0, 1, 2, 1), 13482534660802602598400000),
  ((1, 0, 1, 3, 0), 4983847474401918834442240),
  ((1, 0, 2, 0, 2), 5160210907605329832837120),
  ((1, 0, 2, 1, 1), 12728982687624449936588800),
  ((1, 0, 2, 2, 0), 6904887502057001920757760),
  ((1, 0, 3, 0, 1), 3859867087742701983498240),
  ((1, 0, 3, 1, 0), 4003916566170633285140480),
  ((1, 0, 4, 0, 0), 712249624414164408401920),
  ((1, 1, 0, 0, 3), 3826683688452926314905600),
  ((1, 1, 0, 1, 2), 14464201124346365141319680),
  ((1, 1, 0, 2, 1), 17544841583023195412234240),
  ((1, 1, 0, 3, 0), 6337468443481743105720320),
  ((1, 1, 1, 0, 2), 14186983086333652479508480),
  ((1, 1, 1, 1, 1), 33763112465724005500846080),
  ((1, 1, 1, 2, 0), 17965152064088196655349760),
  ((1, 1, 2, 0, 1), 15453291928404218764328960),
  ((1, 1, 2, 1, 0), 15901115526312012669255680),
  ((1, 1, 3, 0, 0), 3939422035829601904885760),
  ((1, 2, 0, 0, 2), 8585566572660619338055680),
  ((1, 2, 0, 1, 1), 19845560881965428947025920),
  ((1, 2, 0, 2, 0), 10356252297874531425976320),
  ((1, 2, 1, 0, 1), 18031229265359164960931840),
  ((1, 2, 1, 1, 0), 18277523434725518865858560),
  ((1, 2, 2, 0, 0), 6785962537766195955630080),
  ((1, 3, 0, 0, 1), 6901885667334451743948800),
  ((1, 3, 0, 1, 0), 6851305011756623045591040),
  ((1, 3, 1, 0, 0), 5075889043886487394058240),
  ((1, 4, 0, 0, 0), 1256327097077164673925120),
  ((2, 0, 0, 0, 3), 2201877685972908386549760),
  ((2, 0, 0, 1, 2), 8348659754960678257950720),
  ((2, 0, 0, 2, 1), 10040445025891413393408000),
  ((2, 0, 0, 3, 0), 3611059231840596781957120),
  ((2, 0, 1, 0, 2), 8473223924118815668961280),
  ((2, 0, 1, 1, 1), 20016640127878301608837120),
  ((2, 0, 1, 2, 0), 10636300367591927756881920),
  ((2, 0, 2, 0, 1), 9505617112607176510668800),
  ((2, 0, 2, 1, 0), 9845285289918833463132160),
  ((2, 0, 3, 0, 0), 2619194791385754429030400),
  ((2, 1, 0, 0, 2), 10216250621160768767262720),
  ((2, 1, 0, 1, 1), 23472850881230047805440000),
  ((2, 1, 0, 2, 0), 12253555196883480855183360),
  ((2, 1, 1, 0, 1), 22154066716345299217940480),
  ((2, 1, 1, 1, 0), 22625099841467173122867200),
  ((2, 1, 2, 0, 0), 9051299046131696385392640),
  ((2, 2, 0, 0, 1), 12597208177626904744427520),
  ((2, 2, 0, 1, 0), 12632643898418881696890880),
  ((2, 2, 1, 0, 0), 10089779830109471520849920),
  ((2, 3, 0, 0, 0), 3375071850300482824437760),
  ((3, 0, 0, 0, 2), 3944904383014861484851200),
  ((3, 0, 0, 1, 1), 8997770519495439726673920),
  ((3, 0, 0, 2, 0), 4689229118034965514158080),
  ((3, 0, 1, 0, 1), 8743221632883306025451520),
  ((3, 0, 1, 1, 0), 8954721150484357327093760),
  ((3, 0, 2, 0, 0), 3792889379734974504632320),
  ((3, 1, 0, 0, 1), 9851183386349022782423040),
  ((3, 1, 0, 1, 0), 9929162101502714084065280),
  ((3, 1, 1, 0, 0), 8391031511514865766236160),
  ((3, 2, 0, 0, 0), 4234505113334278533939200),
  ((4, 0, 0, 0, 1), 2803423506606718310154240),
  ((4, 0, 0, 1, 0), 2831835034526661135564800),
  ((4, 0, 1, 0, 0), 2492868355032581346426880),
  ((4, 1, 0, 0, 0), 2521279882952524171837440),
  ((5, 0, 0, 0, 0), 577731618073309357277184)
]


private theorem polynomial28_degree : ∀ t ∈ polynomial28, degree t.1 = 5 := by decide +kernel

private theorem polynomial28_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial28 x :=
  eval_nonnegative polynomial28 (by decide +kernel) x hx


private noncomputable def polynomial29 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 499730529331375531622400),
  ((0, 0, 0, 2, 3), 1015552145437543198883840),
  ((0, 0, 0, 3, 2), 1036713064050887564984320),
  ((0, 0, 0, 4, 1), 641645358134592971735040),
  ((0, 0, 0, 5, 0), 145648557544987159429120),
  ((0, 0, 1, 0, 4), 450775253532598146170880),
  ((0, 0, 1, 1, 3), 2092914116575976855961600),
  ((0, 0, 1, 2, 2), 3475196548652158382243840),
  ((0, 0, 1, 3, 1), 2921292425015582345134080),
  ((0, 0, 1, 4, 0), 828361873638798411694080),
  ((0, 0, 2, 0, 3), 1084621279704810753884160),
  ((0, 0, 2, 1, 2), 3598163342761185359953920),
  ((0, 0, 2, 2, 1), 4466875803093520495411200),
  ((0, 0, 2, 3, 0), 1657684209098899149291520),
  ((0, 0, 3, 0, 2), 1035744682492903776583680),
  ((0, 0, 3, 1, 1), 2495893987064644310138880),
  ((0, 0, 3, 2, 0), 1341991231057967805890560),
  ((0, 0, 4, 0, 1), 541236287874873528483840),
  ((0, 0, 4, 1, 0), 527769167536256353894400),
  ((0, 0, 5, 0, 0), 69184929014982969163776),
  ((0, 1, 0, 0, 4), 401819977733820760719360),
  ((0, 1, 0, 1, 3), 2154723942276867314155520),
  ((0, 1, 0, 2, 2), 3840253905151654069534720),
  ((0, 1, 0, 3, 1), 3276003417492792803328000),
  ((0, 1, 0, 4, 0), 928480959552661026242560),
  ((0, 1, 1, 0, 3), 2337008480095462804684800),
  ((0, 1, 1, 1, 2), 8130205908080374610657280),
  ((0, 1, 1, 2, 1), 10113415952626004881571840),
  ((0, 1, 1, 3, 0), 3732968413159479595499520),
  ((0, 1, 2, 0, 2), 3489753309746875575828480),
  ((0, 1, 2, 1, 1), 8420504473667541422571520),
  ((0, 1, 2, 2, 0), 4500939782921107663749120),
  ((0, 1, 3, 0, 1), 2349160172454728077148160),
  ((0, 1, 3, 1, 0), 2284281941944419378790400),
  ((0, 1, 4, 0, 0), 375494820168715741429760),
  ((0, 2, 0, 0, 3), 1259646508957029147607040),
  ((0, 2, 0, 1, 2), 4289952002928720541122560),
  ((0, 2, 0, 2, 1), 5199410826386815676579840),
  ((0, 2, 0, 3, 0), 1876006494054157543014400),
  ((0, 2, 1, 0, 2), 3443879405834227154944000),
  ((0, 2, 1, 1, 1), 8096695136877124580802560),
  ((0, 2, 1, 2, 0), 4200953362994379242864640),
  ((0, 2, 2, 0, 1), 3133653005319894791618560),
  ((0, 2, 2, 1, 0), 2875229024556671744081920),
  ((0, 2, 3, 0, 0), 602802813684599761141760),
  ((0, 3, 0, 0, 2), 865935602913244589588480),
  ((0, 3, 0, 1, 1), 1931522873660205936148480),
  ((0, 3, 0, 2, 0), 924629081275428618895360),
  ((0, 3, 1, 0, 1), 1220554730604456837120000),
  ((0, 3, 1, 1, 0), 849534167248068138762240),
  ((0, 3, 2, 0, 0), 233509633421207656202240),
  ((0, 4, 0, 0, 1), 127396646887176934522880),
  ((0, 4, 0, 1, 0), -37547457013680240066560),
  ((0, 4, 1, 0, 0), 60150171269116985344000),
  ((0, 5, 0, 0, 0), 31569559910382842150912),
  ((1, 0, 0, 0, 4), 352864701935043375267840),
  ((1, 0, 0, 1, 3), 2216533767977757772349440),
  ((1, 0, 0, 2, 2), 4205311261651149756825600),
  ((1, 0, 0, 3, 1), 3630714409970003261521920),
  ((1, 0, 0, 4, 0), 1028600045466523640791040),
  ((1, 0, 1, 0, 3), 2550493139707402424156160),
  ((1, 0, 1, 1, 2), 9408057947808353469071360),
  ((1, 0, 1, 2, 1), 11797975306714303739985920),
  ((1, 0, 1, 3, 0), 4358407943780699214970880),
  ((1, 0, 2, 0, 2), 4324982108676102704332800),
  ((1, 0, 2, 1, 1), 10574743580645995679580160),
  ((1, 0, 2, 2, 0), 5702913642489054792253440),
  ((1, 0, 3, 0, 1), 3104513630098715030323200),
  ((1, 0, 3, 1, 0), 3144099254057526331965440),
  ((1, 0, 4, 0, 0), 543872222291440074915840),
  ((1, 1, 0, 0, 3), 2884452511437047075962880),
  ((1, 1, 0, 1, 2), 10405493372314407424491520),
  ((1, 1, 0, 2, 1), 12703807383518597695406080),
  ((1, 1, 0, 3, 0), 4602415705695303866777600),
  ((1, 1, 1, 0, 2), 9157638568049063965491200),
  ((1, 1, 1, 1, 1), 21843167474722828472811520),
  ((1, 1, 1, 2, 0), 11529805059490648141332480),
  ((1, 1, 2, 0, 1), 9081327821116937045278720),
  ((1, 1, 2, 1, 0), 8931059260949850950205440),
  ((1, 1, 3, 0, 0), 1923030058128447236997120),
  ((1, 2, 0, 0, 2), 3954891881891860253245440),
  ((1, 2, 0, 1, 1), 9139360091204230777405440),
  ((1, 2, 0, 2, 0), 4626181500947692341166080),
  ((1, 2, 1, 0, 1), 6699989643259375779840000),
  ((1, 2, 1, 1, 0), 6011230163115329684766720),
  ((1, 2, 2, 0, 0), 1508925503003272381726720),
  ((1, 3, 0, 0, 1), 1420206398438173594091520),
  ((1, 3, 0, 1, 0), 923365774778424895733760),
  ((1, 3, 1, 0, 0), 252095022125732069376000),
  ((1, 4, 0, 0, 0), -104793932631740189245440),
  ((2, 0, 0, 0, 3), 1677784049972493347717120),
  ((2, 0, 0, 1, 2), 6217423624165193141452800),
  ((2, 0, 0, 2, 1), 7562162241635448276910080),
  ((2, 0, 0, 3, 0), 2734971037294261743124480),
  ((2, 0, 1, 0, 2), 5836155413595679111249920),
  ((2, 0, 1, 1, 1), 13901569985111708493414400),
  ((2, 0, 1, 2, 0), 7373739280894711199170560),
  ((2, 0, 2, 0, 1), 6133654937380288952401920),
  ((2, 0, 2, 1, 0), 6208043696815465904865280),
  ((2, 0, 3, 0, 0), 1465613023489512285470720),
  ((2, 1, 0, 0, 2), 5454887203026165081047040),
  ((2, 1, 0, 1, 1), 12678815486952520433008640),
  ((2, 1, 0, 2, 0), 6542565449906637168967680),
  ((2, 1, 1, 0, 1), 10304190728816203241881600),
  ((2, 1, 1, 1, 0), 9970588595549597146808320),
  ((2, 1, 2, 0, 0), 3014775766201983953797120),
  ((2, 2, 0, 0, 1), 3964782985339943025377280),
  ((2, 2, 0, 1, 0), 3428023145642959977840640),
  ((2, 2, 1, 0, 0), 1530452371670967517184000),
  ((2, 3, 0, 0, 0), -122372800767008314490880),
  ((3, 0, 0, 0, 2), 2340075629281130736517120),
  ((3, 0, 0, 1, 1), 5420729394819658230005760),
  ((3, 0, 0, 2, 0), 2816469624630194765824000),
  ((3, 0, 1, 0, 1), 4722569999029228033802240),
  ((3, 0, 1, 1, 0), 4708018671712519335444480),
  ((3, 0, 2, 0, 0), 1633456383994696651571200),
  ((3, 1, 0, 0, 1), 4024410603238797837598720),
  ((3, 1, 0, 1, 0), 3783098094164649139240960),
  ((3, 1, 1, 0, 0), 2222779891073652726169600),
  ((3, 2, 0, 0, 0), 331230843991328156549120),
  ((4, 0, 0, 0, 1), 1365787033821656197693440),
  ((4, 0, 0, 1, 0), 1329300388240159023104000),
  ((4, 0, 1, 0, 0), 912333616870017515028480),
  ((4, 1, 0, 0, 0), 495366845499876006952960),
  ((5, 0, 0, 0, 0), 175169394257704068087808)
]


private theorem polynomial29_degree : ∀ t ∈ polynomial29, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial30 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 14424808113043140677468160),
  ((0, 0, 0, 2, 3), 35439380773371517285171200),
  ((0, 0, 0, 3, 2), 40131418300178027060920320),
  ((0, 0, 0, 4, 1), 22351958245123168644628480),
  ((0, 0, 0, 5, 0), 3868787195323936949665792),
  ((0, 0, 1, 0, 4), 14424808113043140677468160),
  ((0, 0, 1, 1, 3), 70878761546743034570342400),
  ((0, 0, 1, 2, 2), 120394254900534081182760960),
  ((0, 0, 1, 3, 1), 89407832980492674578513920),
  ((0, 0, 1, 4, 0), 19343935976619684748328960),
  ((0, 0, 2, 0, 3), 34707880950553944124293120),
  ((0, 0, 2, 1, 2), 113406666440128974972518400),
  ((0, 0, 2, 2, 1), 128168266256647653676810240),
  ((0, 0, 2, 3, 0), 37069450599991544853299200),
  ((0, 0, 3, 0, 2), 33143829839772920850677760),
  ((0, 0, 3, 1, 1), 77520866552309958196592640),
  ((0, 0, 3, 2, 0), 33832607893495895566581760),
  ((0, 0, 4, 0, 1), 17319561211995952911482880),
  ((0, 0, 4, 1, 0), 14452223803279553525186560),
  ((0, 0, 5, 0, 0), 2213917728479455013240832),
  ((0, 1, 0, 0, 4), 12858239287482264343019520),
  ((0, 1, 0, 1, 3), 74784271363054809749913600),
  ((0, 1, 0, 2, 2), 120143717757990631364362240),
  ((0, 1, 0, 3, 1), 79915921115182998812098560),
  ((0, 1, 0, 4, 0), 14924078325968910438891520),
  ((0, 1, 1, 0, 3), 74784271363054809749913600),
  ((0, 1, 1, 1, 2), 240287435515981262728724480),
  ((0, 1, 1, 2, 1), 239747763345548996436295680),
  ((0, 1, 1, 3, 0), 59696313303875641755566080),
  ((0, 1, 2, 0, 2), 111672105911900018426511360),
  ((0, 1, 2, 1, 1), 235004967748917296092938240),
  ((0, 1, 2, 2, 0), 87615413858384592964157440),
  ((0, 1, 3, 0, 1), 75173125518551298468741120),
  ((0, 1, 3, 1, 0), 55838201109017902417182720),
  ((0, 1, 4, 0, 0), 12015834245398903725752320),
  ((0, 2, 0, 0, 3), 40308688286624932723425280),
  ((0, 2, 0, 1, 2), 110204140986695268958208000),
  ((0, 2, 0, 2, 1), 94066874629523960737300480),
  ((0, 2, 0, 3, 0), 18961218379608761523240960),
  ((0, 2, 1, 0, 2), 110204140986695268958208000),
  ((0, 2, 1, 1, 1), 188133749259047921474600960),
  ((0, 2, 1, 2, 0), 56883655138826284569722880),
  ((0, 2, 2, 0, 1), 100276896170236633331793920),
  ((0, 2, 2, 1, 0), 57212126797124715403018240),
  ((0, 2, 3, 0, 0), 19289690037907192356536320),
  ((0, 3, 0, 0, 2), 27709939293223826866831360),
  ((0, 3, 0, 1, 1), 39057751379342618787840000),
  ((0, 3, 0, 2, 0), 8721078818596288641105920),
  ((0, 3, 1, 0, 1), 39057751379342618787840000),
  ((0, 3, 1, 1, 0), 17442157637192577282211840),
  ((0, 3, 2, 0, 0), 7472308269478644998471680),
  ((0, 4, 0, 0, 1), 4076692700389661904732160),
  ((0, 4, 0, 1, 0), 1924805480611743531008000),
  ((0, 4, 1, 0, 0), 1924805480611743531008000),
  ((0, 5, 0, 0, 0), 1010225917132250948829184),
  ((1, 0, 0, 0, 4), 11291670461921388008570880),
  ((1, 0, 0, 1, 3), 81615780470636877572997120),
  ((1, 0, 0, 2, 2), 148525572126859339476500480),
  ((1, 0, 0, 3, 1), 107576353132524021313699840),
  ((1, 0, 0, 4, 0), 22151538188512409110446080),
  ((1, 0, 1, 0, 3), 81615780470636877572997120),
  ((1, 0, 1, 1, 2), 297051144253718678953000960),
  ((1, 0, 1, 2, 1), 322729059397572063941099520),
  ((1, 0, 1, 3, 0), 88606152754049636441784320),
  ((1, 0, 2, 0, 2), 138399427477635286538649600),
  ((1, 0, 2, 1, 1), 314497142428206923597742080),
  ((1, 0, 2, 2, 0), 129143187251537424993484800),
  ((1, 0, 3, 0, 1), 99344436163158880970342400),
  ((1, 0, 3, 1, 0), 81074068994975577103400960),
  ((1, 0, 4, 0, 0), 17403911113326082397306880),
  ((1, 1, 0, 0, 3), 92302480365985506430812160),
  ((1, 1, 0, 1, 2), 293044434177570046895718400),
  ((1, 1, 0, 2, 1), 281945174089932640259932160),
  ((1, 1, 0, 3, 0), 64822801205596009917317120),
  ((1, 1, 1, 0, 2), 293044434177570046895718400),
  ((1, 1, 1, 1, 1), 563890348179865280519864320),
  ((1, 1, 1, 2, 0), 194468403616788029751951360),
  ((1, 1, 2, 0, 1), 290602490275741985448919040),
  ((1, 1, 2, 1, 0), 191182564271302331418542080),
  ((1, 1, 3, 0, 0), 61536961860110311583907840),
  ((1, 2, 0, 0, 2), 126556540220539528103854080),
  ((1, 2, 0, 1, 1), 214399668584300024954880000),
  ((1, 2, 0, 2, 0), 54140121835940207143157760),
  ((1, 2, 1, 0, 1), 214399668584300024954880000),
  ((1, 2, 1, 1, 0), 108280243671880414286315520),
  ((1, 2, 2, 0, 0), 48285616096104716215255040),
  ((1, 3, 0, 0, 1), 45446604750021555010928640),
  ((1, 3, 0, 1, 0), 8067040708023426220032000),
  ((1, 3, 1, 0, 0), 8067040708023426220032000),
  ((1, 4, 0, 0, 0), -3353405844215686055854080),
  ((2, 0, 0, 0, 3), 53689089599119787126947840),
  ((2, 0, 0, 1, 2), 186756973235061731559997440),
  ((2, 0, 0, 2, 1), 193646085711423293882368000),
  ((2, 0, 0, 3, 0), 50332747328307402301767680),
  ((2, 0, 1, 0, 2), 186756973235061731559997440),
  ((2, 0, 1, 1, 1), 387292171422846587764736000),
  ((2, 0, 1, 2, 0), 150998241984922206905303040),
  ((2, 0, 2, 0, 1), 196276957996169246476861440),
  ((2, 0, 2, 1, 0), 147565111408279197738598400),
  ((2, 0, 3, 0, 0), 46899616751664393135063040),
  ((2, 1, 0, 0, 2), 174556390496837282593505280),
  ((2, 1, 0, 1, 1), 329734103322118503740211200),
  ((2, 1, 0, 2, 0), 104251946711132257449410560),
  ((2, 1, 1, 0, 1), 329734103322118503740211200),
  ((2, 1, 1, 1, 0), 208503893422264514898821120),
  ((2, 1, 2, 0, 0), 96472824518463486521507840),
  ((2, 2, 0, 0, 1), 126873055530878176812072960),
  ((2, 2, 0, 1, 0), 48974475893470960549888000),
  ((2, 2, 1, 0, 0), 48974475893470960549888000),
  ((2, 3, 0, 0, 0), -3915929624544266063708160),
  ((3, 0, 0, 0, 2), 74882420136996183568547840),
  ((3, 0, 0, 1, 1), 151122239968935297081671680),
  ((3, 0, 0, 2, 0), 55446388502289376492912640),
  ((3, 0, 1, 0, 1), 151122239968935297081671680),
  ((3, 0, 1, 1, 0), 110892777004578752985825280),
  ((3, 0, 2, 0, 0), 52270604287830292850278400),
  ((3, 1, 0, 0, 1), 128781139303641530803159040),
  ((3, 1, 0, 1, 0), 71128956514356887237427200),
  ((3, 1, 1, 0, 0), 71128956514356887237427200),
  ((3, 2, 0, 0, 0), 10599387007722501009571840),
  ((4, 0, 0, 0, 1), 43705185082292998326190080),
  ((4, 0, 0, 1, 0), 29194675739840560480911360),
  ((4, 0, 1, 0, 0), 29194675739840560480911360),
  ((4, 1, 0, 0, 0), 15851739055996032222494720),
  ((5, 0, 0, 0, 0), 5605420616246530178809856)
]


private theorem polynomial30_degree : ∀ t ∈ polynomial30, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial31 : Polynomial := [
  ((0, 0, 0, 0, 5), 122396893374244925957210112),
  ((0, 0, 0, 1, 4), 461593859617380501678981120),
  ((0, 0, 0, 2, 3), 1134060184747888553125478400),
  ((0, 0, 0, 3, 2), 1284205385605696865949450240),
  ((0, 0, 0, 4, 1), 715262663843941396628111360),
  ((0, 0, 0, 5, 0), 123801190250365982389305344),
  ((0, 0, 1, 0, 4), 461593859617380501678981120),
  ((0, 0, 1, 1, 3), 2268120369495777106250956800),
  ((0, 0, 1, 2, 2), 3852616156817090597848350720),
  ((0, 0, 1, 3, 1), 2861050655375765586512445440),
  ((0, 0, 1, 4, 0), 619005951251829911946526720),
  ((0, 0, 2, 0, 3), 1110652190417726211977379840),
  ((0, 0, 2, 1, 2), 3629013326084127199120588800),
  ((0, 0, 2, 2, 1), 4101384520212724917657927680),
  ((0, 0, 2, 3, 0), 1186222419199729435305574400),
  ((0, 0, 3, 0, 2), 1060602554872733467221688320),
  ((0, 0, 3, 1, 1), 2480667729673918662290964480),
  ((0, 0, 3, 2, 0), 1082643452591868658130616320),
  ((0, 0, 4, 0, 1), 554225958783870493167452160),
  ((0, 0, 4, 1, 0), 462471161704945712805969920),
  ((0, 0, 5, 0, 0), 70845367311342560423706624),
  ((0, 1, 0, 0, 4), 386398555990458437625446400),
  ((0, 1, 0, 1, 3), 2502400829339066997166571520),
  ((0, 1, 0, 2, 2), 4298708638157599533453803520),
  ((0, 1, 0, 3, 1), 2999876387963312322012774400),
  ((0, 1, 0, 4, 0), 593209864231701112789401600),
  ((0, 1, 1, 0, 3), 2502400829339066997166571520),
  ((0, 1, 1, 1, 2), 8597417276315199066907607040),
  ((0, 1, 1, 2, 1), 8999629163889936966038323200),
  ((0, 1, 1, 3, 0), 2372839456926804451157606400),
  ((0, 1, 2, 0, 2), 4001144534232564879442575360),
  ((0, 1, 2, 1, 1), 8792033762833987515050885120),
  ((0, 1, 2, 2, 0), 3468137617758752287322275840),
  ((0, 1, 3, 0, 1), 2792280986907362871025336320),
  ((0, 1, 3, 1, 0), 2190596321663895672329338880),
  ((0, 1, 4, 0, 0), 470715925739599777968947200),
  ((0, 2, 0, 0, 3), 1490402066013841810249482240),
  ((0, 2, 0, 1, 2), 4720044387194616379311390720),
  ((0, 2, 0, 2, 1), 4557265075447039159036805120),
  ((0, 2, 0, 3, 0), 1072934135308097389938606080),
  ((0, 2, 1, 0, 2), 4720044387194616379311390720),
  ((0, 2, 1, 1, 1), 9114530150894078318073610240),
  ((0, 2, 1, 2, 0), 3218802405924292169815818240),
  ((0, 2, 2, 0, 1), 4697250755537182922060595200),
  ((0, 2, 2, 1, 0), 3167678419813649956481269760),
  ((0, 2, 3, 0, 0), 1021810149197455176604057600),
  ((0, 3, 0, 0, 2), 1614821160590387284530954240),
  ((0, 3, 0, 1, 1), 2937255053018785778258411520),
  ((0, 3, 0, 2, 0), 890238143471832518906347520),
  ((0, 3, 1, 0, 1), 2937255053018785778258411520),
  ((0, 3, 1, 1, 0), 1780476286943665037812695040),
  ((0, 3, 2, 0, 0), 818005412687508562342051840),
  ((0, 4, 0, 0, 1), 697765354734447845714165760),
  ((0, 4, 0, 1, 0), 318579908672607156038533120),
  ((0, 4, 1, 0, 0), 318579908672607156038533120),
  ((0, 5, 0, 0, 0), 25797437128337362240143360),
  ((1, 0, 0, 0, 4), 361333454781484416274268160),
  ((1, 0, 0, 1, 3), 2611704975060380082335907840),
  ((1, 0, 0, 2, 2), 4752818308059498863248015360),
  ((1, 0, 0, 3, 1), 3442443300240768682038394880),
  ((1, 0, 0, 4, 0), 708849222032397091534274560),
  ((1, 0, 1, 0, 3), 2611704975060380082335907840),
  ((1, 0, 1, 1, 2), 9505636616118997726496030720),
  ((1, 0, 1, 2, 1), 10327329900722306046115184640),
  ((1, 0, 1, 3, 0), 2835396888129588366137098240),
  ((1, 0, 2, 0, 2), 4428781679284329169236787200),
  ((1, 0, 2, 1, 1), 10063908557702621555127746560),
  ((1, 0, 2, 2, 0), 4132581992049197599791513600),
  ((1, 0, 3, 0, 1), 3179021957221084191050956800),
  ((1, 0, 3, 1, 0), 2594370207839218467308830720),
  ((1, 0, 4, 0, 0), 556925155626434636713820160),
  ((1, 1, 0, 0, 3), 3194890553027601290955325440),
  ((1, 1, 0, 1, 2), 10664934090363096160251412480),
  ((1, 1, 0, 2, 1), 10707797528204467648394690560),
  ((1, 1, 0, 3, 0), 2647812733795373032333639680),
  ((1, 1, 1, 0, 2), 10664934090363096160251412480),
  ((1, 1, 1, 1, 1), 21415595056408935296789381120),
  ((1, 1, 1, 2, 0), 7943438201386119097000919040),
  ((1, 1, 2, 0, 1), 10930502500289287654442270720),
  ((1, 1, 2, 1, 0), 7781004593405771630331822080),
  ((1, 1, 3, 0, 0), 2485379125815025565664542720),
  ((1, 2, 0, 0, 2), 5602532653001621151972065280),
  ((1, 2, 0, 1, 1), 10617876761082743389442539520),
  ((1, 2, 0, 2, 0), 3431865446120582812165734400),
  ((1, 2, 1, 0, 1), 10617876761082743389442539520),
  ((1, 2, 1, 1, 0), 6863730892241165624331468800),
  ((1, 2, 2, 0, 0), 3184344623972180542472847360),
  ((1, 3, 0, 0, 1), 3441427496207497977397248000),
  ((1, 3, 0, 1, 0), 1744726259989593003822940160),
  ((1, 3, 1, 0, 0), 1744726259989593003822940160),
  ((1, 4, 0, 0, 0), 224093910470160129258946560),
  ((2, 0, 0, 0, 3), 1718050867171833188062330880),
  ((2, 0, 0, 1, 2), 5976223143521975409919918080),
  ((2, 0, 0, 2, 1), 6196674742765545404235776000),
  ((2, 0, 0, 3, 0), 1610647914505836873656565760),
  ((2, 0, 1, 0, 2), 5976223143521975409919918080),
  ((2, 0, 1, 1, 1), 12393349485531090808471552000),
  ((2, 0, 1, 2, 0), 4831943743517510620969697280),
  ((2, 0, 2, 0, 1), 6280862655877415887259566080),
  ((2, 0, 2, 1, 0), 4722083565064934327635148800),
  ((2, 0, 3, 0, 0), 1500787736053260580322017280),
  ((2, 1, 0, 0, 2), 6387258414525213332786380800),
  ((2, 1, 0, 1, 1), 12529613171662790319763619840),
  ((2, 1, 0, 2, 0), 4329457795488006190850375680),
  ((2, 1, 1, 0, 1), 12529613171662790319763619840),
  ((2, 1, 1, 1, 0), 8658915590976012381700751360),
  ((2, 1, 2, 0, 0), 4052554198111269841157488640),
  ((2, 2, 0, 0, 1), 6203580671484486073429524480),
  ((2, 2, 0, 1, 0), 3500235199004679881181102080),
  ((2, 2, 1, 0, 0), 3500235199004679881181102080),
  ((2, 3, 0, 0, 0), 716187487588258928352296960),
  ((3, 0, 0, 0, 2), 2396237444383877874193530880),
  ((3, 0, 0, 1, 1), 4835911679005929506613493760),
  ((3, 0, 0, 2, 0), 1774284432073260047773204480),
  ((3, 0, 1, 0, 1), 4835911679005929506613493760),
  ((3, 0, 1, 1, 0), 3548568864146520095546408960),
  ((3, 0, 2, 0, 0), 1672659337210569371208908800),
  ((3, 1, 0, 0, 1), 4857630074125016385726709760),
  ((3, 1, 0, 1, 0), 3006522551579506066577162240),
  ((3, 1, 1, 0, 0), 3006522551579506066577162240),
  ((3, 2, 0, 0, 0), 1040484395153375453501194240),
  ((4, 0, 0, 0, 1), 1398565922633375946438082560),
  ((4, 0, 0, 1, 0), 934229623674897935389163520),
  ((4, 0, 1, 0, 0), 934229623674897935389163520),
  ((4, 1, 0, 0, 0), 702061474195658929864704000),
  ((5, 0, 0, 0, 0), 179373459719888965721915392)
]


private theorem polynomial31_degree : ∀ t ∈ polynomial31, degree t.1 = 5 := by decide +kernel

private theorem polynomial31_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial31 x :=
  eval_nonnegative polynomial31 (by decide +kernel) x hx


private noncomputable def polynomial32 : Polynomial := [
  ((0, 0, 0, 0, 5), 122396893374244925957210112),
  ((0, 0, 0, 1, 4), 461593859617380501678981120),
  ((0, 0, 0, 2, 3), 1134060184747888553125478400),
  ((0, 0, 0, 3, 2), 1284205385605696865949450240),
  ((0, 0, 0, 4, 1), 715262663843941396628111360),
  ((0, 0, 0, 5, 0), 123801190250365982389305344),
  ((0, 0, 1, 0, 4), 461593859617380501678981120),
  ((0, 0, 1, 1, 3), 2268120369495777106250956800),
  ((0, 0, 1, 2, 2), 3852616156817090597848350720),
  ((0, 0, 1, 3, 1), 2861050655375765586512445440),
  ((0, 0, 1, 4, 0), 619005951251829911946526720),
  ((0, 0, 2, 0, 3), 1110652190417726211977379840),
  ((0, 0, 2, 1, 2), 3629013326084127199120588800),
  ((0, 0, 2, 2, 1), 4101384520212724917657927680),
  ((0, 0, 2, 3, 0), 1186222419199729435305574400),
  ((0, 0, 3, 0, 2), 1060602554872733467221688320),
  ((0, 0, 3, 1, 1), 2480667729673918662290964480),
  ((0, 0, 3, 2, 0), 1082643452591868658130616320),
  ((0, 0, 4, 0, 1), 554225958783870493167452160),
  ((0, 0, 4, 1, 0), 462471161704945712805969920),
  ((0, 0, 5, 0, 0), 70845367311342560423706624),
  ((0, 1, 0, 0, 4), 411463657199432458976624640),
  ((0, 1, 0, 1, 3), 2393096683617753911997235200),
  ((0, 1, 0, 2, 2), 3844598968255700203659591680),
  ((0, 1, 0, 3, 1), 2557309475685855961987153920),
  ((0, 1, 0, 4, 0), 477570506431005134044528640),
  ((0, 1, 1, 0, 3), 2393096683617753911997235200),
  ((0, 1, 1, 1, 2), 7689197936511400407319183360),
  ((0, 1, 1, 2, 1), 7671928427057567885961461760),
  ((0, 1, 1, 3, 0), 1910282025724020536178114560),
  ((0, 1, 2, 0, 2), 3573507389180800589648363520),
  ((0, 1, 2, 1, 1), 7520158967965353474974023680),
  ((0, 1, 2, 2, 0), 2803693243468306974853038080),
  ((0, 1, 3, 0, 1), 2405540016593641550999715840),
  ((0, 1, 3, 1, 0), 1786822435488572877349847040),
  ((0, 1, 4, 0, 0), 384506695852764919224074240),
  ((0, 2, 0, 0, 3), 1289878025171997847149608960),
  ((0, 2, 0, 1, 2), 3526532511574248606662656000),
  ((0, 2, 0, 2, 1), 3010139988144766743593615360),
  ((0, 2, 0, 3, 0), 606758988147480368743710720),
  ((0, 2, 1, 0, 2), 3526532511574248606662656000),
  ((0, 2, 1, 1, 1), 6020279976289533487187230720),
  ((0, 2, 1, 2, 0), 1820276964442441106231132160),
  ((0, 2, 2, 0, 1), 3208860677447572266617405440),
  ((0, 2, 2, 1, 0), 1830788057507990892896583680),
  ((0, 2, 3, 0, 0), 617270081213030155409162240),
  ((0, 3, 0, 0, 2), 886718057383162459738603520),
  ((0, 3, 0, 1, 1), 1249848044138963801210880000),
  ((0, 3, 0, 2, 0), 279074522195081236515389440),
  ((0, 3, 1, 0, 1), 1249848044138963801210880000),
  ((0, 3, 1, 1, 0), 558149044390162473030778880),
  ((0, 3, 2, 0, 0), 239113864623316639951093760),
  ((0, 4, 0, 0, 1), 130454166412469180951429120),
  ((0, 4, 0, 1, 0), 61593775379575792992256000),
  ((0, 4, 1, 0, 0), 61593775379575792992256000),
  ((0, 5, 0, 0, 0), 32327229348232030362533888),
  ((1, 0, 0, 0, 4), 386398555990458437625446400),
  ((1, 0, 0, 1, 3), 2502400829339066997166571520),
  ((1, 0, 0, 2, 2), 4298708638157599533453803520),
  ((1, 0, 0, 3, 1), 2999876387963312322012774400),
  ((1, 0, 0, 4, 0), 593209864231701112789401600),
  ((1, 0, 1, 0, 3), 2502400829339066997166571520),
  ((1, 0, 1, 1, 2), 8597417276315199066907607040),
  ((1, 0, 1, 2, 1), 8999629163889936966038323200),
  ((1, 0, 1, 3, 0), 2372839456926804451157606400),
  ((1, 0, 2, 0, 2), 4001144534232564879442575360),
  ((1, 0, 2, 1, 1), 8792033762833987515050885120),
  ((1, 0, 2, 2, 0), 3468137617758752287322275840),
  ((1, 0, 3, 0, 1), 2792280986907362871025336320),
  ((1, 0, 3, 1, 0), 2190596321663895672329338880),
  ((1, 0, 4, 0, 0), 470715925739599777968947200),
  ((1, 1, 0, 0, 3), 2766717711027765950042603520),
  ((1, 1, 0, 1, 2), 8215243458415369356994150400),
  ((1, 1, 0, 2, 1), 7521262773583688987752529920),
  ((1, 1, 0, 3, 0), 1643923807437016527420784640),
  ((1, 1, 1, 0, 2), 8215243458415369356994150400),
  ((1, 1, 1, 1, 1), 15042525547167377975505059840),
  ((1, 1, 1, 2, 0), 4931771422311049582262353920),
  ((1, 1, 2, 0, 1), 7858500521859444033800110080),
  ((1, 1, 2, 1, 0), 4889709085848828195593256960),
  ((1, 1, 3, 0, 0), 1601861470974795140751687680),
  ((1, 2, 0, 0, 2), 3354981729603376139269570560),
  ((1, 2, 0, 1, 1), 5305166763557246101094400000),
  ((1, 2, 0, 2, 0), 1284853732667665169063608320),
  ((1, 2, 1, 0, 1), 5305166763557246101094400000),
  ((1, 2, 1, 1, 0), 2569707465335330338127216640),
  ((1, 2, 2, 0, 0), 1131240654472650419370721280),
  ((1, 3, 0, 0, 1), 988054008825283242077716480),
  ((1, 3, 0, 1, 0), 252260202087526405505024000),
  ((1, 3, 1, 0, 0), 252260202087526405505024000),
  ((1, 4, 0, 0, 0), 27163579863129099012669440),
  ((2, 0, 0, 0, 3), 1490402066013841810249482240),
  ((2, 0, 0, 1, 2), 4720044387194616379311390720),
  ((2, 0, 0, 2, 1), 4557265075447039159036805120),
  ((2, 0, 0, 3, 0), 1072934135308097389938606080),
  ((2, 0, 1, 0, 2), 4720044387194616379311390720),
  ((2, 0, 1, 1, 1), 9114530150894078318073610240),
  ((2, 0, 1, 2, 0), 3218802405924292169815818240),
  ((2, 0, 2, 0, 1), 4697250755537182922060595200),
  ((2, 0, 2, 1, 0), 3167678419813649956481269760),
  ((2, 0, 3, 0, 0), 1021810149197455176604057600),
  ((2, 1, 0, 0, 2), 4086394310540702555213660160),
  ((2, 1, 0, 1, 1), 7005653557029971280107929600),
  ((2, 1, 0, 2, 0), 1909563414710412301272350720),
  ((2, 1, 1, 0, 1), 7005653557029971280107929600),
  ((2, 1, 1, 1, 0), 3819126829420824602544701440),
  ((2, 1, 2, 0, 0), 1723687852152870831579463680),
  ((2, 2, 0, 0, 1), 2301384207866246506186014720),
  ((2, 2, 0, 1, 0), 677795447209693603168256000),
  ((2, 2, 1, 0, 0), 677795447209693603168256000),
  ((2, 3, 0, 0, 0), -57818350640676006390661120),
  ((3, 0, 0, 0, 2), 1614821160590387284530954240),
  ((3, 0, 0, 1, 1), 2937255053018785778258411520),
  ((3, 0, 0, 2, 0), 890238143471832518906347520),
  ((3, 0, 1, 0, 1), 2937255053018785778258411520),
  ((3, 0, 1, 1, 0), 1780476286943665037812695040),
  ((3, 0, 2, 0, 0), 818005412687508562342051840),
  ((3, 1, 0, 0, 1), 2140695341668084788316078080),
  ((3, 1, 0, 1, 0), 803913009391264244485324800),
  ((3, 1, 1, 0, 0), 803913009391264244485324800),
  ((3, 2, 0, 0, 0), -44666311039527616113541120),
  ((4, 0, 0, 0, 1), 697765354734447845714165760),
  ((4, 0, 0, 1, 0), 318579908672607156038533120),
  ((4, 0, 1, 0, 0), 318579908672607156038533120),
  ((4, 1, 0, 0, 0), 33880460813213493142487040),
  ((5, 0, 0, 0, 0), 25797437128337362240143360)
]


private theorem polynomial32_degree : ∀ t ∈ polynomial32, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial33 : Polynomial := [
  ((0, 0, 0, 0, 5), 3916700587975837630630723584),
  ((0, 0, 0, 1, 4), 14771003507756176053727395840),
  ((0, 0, 0, 2, 3), 36289925911932433700015308800),
  ((0, 0, 0, 3, 2), 41094572339382299710382407680),
  ((0, 0, 0, 4, 1), 22888405243006124692099563520),
  ((0, 0, 0, 5, 0), 3961638088011711436457771008),
  ((0, 0, 1, 0, 4), 14771003507756176053727395840),
  ((0, 0, 1, 1, 3), 72579851823864867400030617600),
  ((0, 0, 1, 2, 2), 123283717018146899131147223040),
  ((0, 0, 1, 3, 1), 91553620972024498768398254080),
  ((0, 0, 1, 4, 0), 19808190440058557182288855040),
  ((0, 0, 2, 0, 3), 35540870093367238783276154880),
  ((0, 0, 2, 1, 2), 116128426434692070371858841600),
  ((0, 0, 2, 2, 1), 131244304646807197365053685760),
  ((0, 0, 2, 3, 0), 37959117414391341929778380800),
  ((0, 0, 3, 0, 2), 33939281755927470951094026240),
  ((0, 0, 3, 1, 1), 79381367349565397193310863360),
  ((0, 0, 3, 2, 0), 34644590482939797060179722240),
  ((0, 0, 4, 0, 1), 17735230681083855781358469120),
  ((0, 0, 4, 1, 0), 14799077174558262809791037440),
  ((0, 0, 5, 0, 0), 2267051753962961933558611968),
  ((0, 1, 0, 0, 4), 12765795411038254345633136640),
  ((0, 1, 0, 1, 3), 78327960207309134546620907520),
  ((0, 1, 0, 2, 2), 130292921702612795793814323200),
  ((0, 1, 0, 3, 1), 88914973818386692543998853120),
  ((0, 1, 0, 4, 0), 17132485930603299949342883840),
  ((0, 1, 1, 0, 3), 78327960207309134546620907520),
  ((0, 1, 1, 1, 2), 260585843405225591587628646400),
  ((0, 1, 1, 2, 1), 266744921455160077631996559360),
  ((0, 1, 1, 3, 0), 68529943722413199797371535360),
  ((0, 1, 2, 0, 2), 121194430774613847505455022080),
  ((0, 1, 2, 1, 1), 260995083692789455840398540800),
  ((0, 1, 2, 2, 0), 100349293779632948194805022720),
  ((0, 1, 3, 0, 1), 83165136056016070752400834560),
  ((0, 1, 3, 1, 0), 63638700114439496794866974720),
  ((0, 1, 4, 0, 0), 13683561945477835155088343040),
  ((0, 2, 0, 0, 3), 44375982417708844859533557760),
  ((0, 2, 0, 1, 2), 131694562857473874743745576960),
  ((0, 2, 0, 2, 1), 120709342697403959123063603200),
  ((0, 2, 0, 3, 0), 26588935447140754288824811520),
  ((0, 2, 1, 0, 2), 131694562857473874743745576960),
  ((0, 2, 1, 1, 1), 241418685394807918246127206400),
  ((0, 2, 1, 2, 0), 79766806341422262866474434560),
  ((0, 2, 2, 0, 1), 126116895638753593779824885760),
  ((0, 2, 2, 1, 0), 79105404505363752359768883200),
  ((0, 2, 3, 0, 0), 25927533611082243782119260160),
  ((0, 3, 0, 0, 2), 39771661032470513755011153920),
  ((0, 3, 0, 1, 1), 65991693670979867842686484480),
  ((0, 3, 0, 2, 0), 17454919252179964903030784000),
  ((0, 3, 1, 0, 1), 65991693670979867842686484480),
  ((0, 3, 1, 1, 0), 34909838504359929806061568000),
  ((0, 3, 2, 0, 0), 15648191135745385812973322240),
  ((0, 4, 0, 0, 1), 12516706159013063126490808320),
  ((0, 4, 0, 1, 0), 4228284685481334404378787840),
  ((0, 4, 1, 0, 0), 4228284685481334404378787840),
  ((0, 5, 0, 0, 0), 16684045472708362253631488),
  ((1, 0, 0, 0, 4), 12364753791694670004014284800),
  ((1, 0, 0, 1, 3), 80076826538850143909330288640),
  ((1, 0, 0, 2, 2), 137558676421043185070521712640),
  ((1, 0, 0, 3, 1), 95996044414825994304408780800),
  ((1, 0, 0, 4, 0), 18982715655414435609260851200),
  ((1, 0, 1, 0, 3), 80076826538850143909330288640),
  ((1, 0, 1, 1, 2), 275117352842086370141043425280),
  ((1, 0, 1, 2, 1), 287988133244477982913226342400),
  ((1, 0, 1, 3, 0), 75930862621657742437043404800),
  ((1, 0, 2, 0, 2), 128036625095442076142162411520),
  ((1, 0, 2, 1, 1), 281345080410687600481628323840),
  ((1, 0, 2, 2, 0), 110980403768280073194312826880),
  ((1, 0, 3, 0, 1), 89352991581035611872810762240),
  ((1, 0, 3, 1, 0), 70099082293244661514538844160),
  ((1, 0, 4, 0, 0), 15062909623667192895006310400),
  ((1, 1, 0, 0, 3), 91960349488887193128665088000),
  ((1, 1, 0, 1, 2), 282485315724873633849870909440),
  ((1, 1, 0, 2, 1), 266172686791644276893218242560),
  ((1, 1, 0, 3, 0), 60636673248851380916767948800),
  ((1, 1, 1, 0, 2), 282485315724873633849870909440),
  ((1, 1, 1, 1, 1), 532345373583288553786436485120),
  ((1, 1, 1, 2, 0), 181910019746554142750303846400),
  ((1, 1, 2, 0, 1), 276048032526940958046740807680),
  ((1, 1, 2, 1, 0), 179601054807618049736892743680),
  ((1, 1, 3, 0, 0), 58327708309915287903356846080),
  ((1, 2, 0, 0, 2), 130977870659647544826318028800),
  ((1, 2, 0, 1, 1), 225025912293388367968683950080),
  ((1, 2, 0, 2, 0), 62197559940031898626618818560),
  ((1, 2, 1, 0, 1), 225025912293388367968683950080),
  ((1, 2, 1, 1, 0), 124395119880063797253237637120),
  ((1, 2, 2, 0, 0), 56261060774727342156446433280),
  ((1, 3, 0, 0, 1), 59215879473999288009018572800),
  ((1, 3, 0, 1, 0), 21175639037484539877806571520),
  ((1, 3, 1, 0, 0), 21175639037484539877806571520),
  ((1, 4, 0, 0, 0), 84073948715470043322777600),
  ((2, 0, 0, 0, 3), 47692866112442937927983431680),
  ((2, 0, 0, 1, 2), 151041420390227724137964503040),
  ((2, 0, 0, 2, 1), 145832482414305253089177763840),
  ((2, 0, 0, 3, 0), 34333892329859116478035394560),
  ((2, 0, 1, 0, 2), 151041420390227724137964503040),
  ((2, 0, 1, 1, 1), 291664964828610506178355527680),
  ((2, 0, 1, 2, 0), 103001676989577349434106183680),
  ((2, 0, 2, 0, 1), 150312024177189853505939046400),
  ((2, 0, 2, 1, 0), 101365709434036798607400632320),
  ((2, 0, 3, 0, 0), 32697924774318565651329843200),
  ((2, 1, 0, 0, 2), 142893724676989830540904366080),
  ((2, 1, 0, 1, 1), 253078699457381257838130626560),
  ((2, 1, 0, 2, 0), 73284445522014557727862292480),
  ((2, 1, 1, 0, 1), 253078699457381257838130626560),
  ((2, 1, 1, 1, 0), 146568891044029115455724584960),
  ((2, 1, 2, 0, 0), 66843265443446344297689907200),
  ((2, 2, 0, 0, 1), 103280498890217503563353948160),
  ((2, 2, 0, 1, 0), 40008111419353034182843432960),
  ((2, 2, 1, 0, 0), 40008111419353034182843432960),
  ((2, 3, 0, 0, 0), 1077759409613582906100285440),
  ((3, 0, 0, 0, 2), 51674277138892393104990535680),
  ((3, 0, 0, 1, 1), 93992161696601144904269168640),
  ((3, 0, 0, 2, 0), 28487620591098640605003120640),
  ((3, 0, 1, 0, 1), 93992161696601144904269168640),
  ((3, 0, 1, 1, 0), 56975241182197281210006241280),
  ((3, 0, 2, 0, 0), 26176173206000273994945658880),
  ((3, 1, 0, 0, 1), 78908108169694018738763857920),
  ((3, 1, 0, 1, 0), 33251722305307085898231316480),
  ((3, 1, 1, 0, 0), 33251722305307085898231316480),
  ((3, 2, 0, 0, 0), 2790639227973599830862725120),
  ((4, 0, 0, 0, 1), 22328491351502331062853304320),
  ((4, 0, 0, 1, 0), 10194557077523428993233059840),
  ((4, 0, 1, 0, 0), 10194557077523428993233059840),
  ((4, 1, 0, 0, 0), 2605882343278404869491261440),
  ((5, 0, 0, 0, 0), 825517988106795591684587520)
]


private theorem polynomial33_degree : ∀ t ∈ polynomial33, degree t.1 = 5 := by decide +kernel

private theorem polynomial33_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial33 x :=
  eval_nonnegative polynomial33 (by decide +kernel) x hx


private noncomputable def polynomial34 : Polynomial := [
  ((0, 0, 0, 0, 5), 3916700587975837630630723584),
  ((0, 0, 0, 1, 4), 14771003507756176053727395840),
  ((0, 0, 0, 2, 3), 36289925911932433700015308800),
  ((0, 0, 0, 3, 2), 41094572339382299710382407680),
  ((0, 0, 0, 4, 1), 22888405243006124692099563520),
  ((0, 0, 0, 5, 0), 3961638088011711436457771008),
  ((0, 0, 1, 0, 4), 14771003507756176053727395840),
  ((0, 0, 1, 1, 3), 72579851823864867400030617600),
  ((0, 0, 1, 2, 2), 123283717018146899131147223040),
  ((0, 0, 1, 3, 1), 91553620972024498768398254080),
  ((0, 0, 1, 4, 0), 19808190440058557182288855040),
  ((0, 0, 2, 0, 3), 35540870093367238783276154880),
  ((0, 0, 2, 1, 2), 116128426434692070371858841600),
  ((0, 0, 2, 2, 1), 131244304646807197365053685760),
  ((0, 0, 2, 3, 0), 37959117414391341929778380800),
  ((0, 0, 3, 0, 2), 33939281755927470951094026240),
  ((0, 0, 3, 1, 1), 79381367349565397193310863360),
  ((0, 0, 3, 2, 0), 34644590482939797060179722240),
  ((0, 0, 4, 0, 1), 17735230681083855781358469120),
  ((0, 0, 4, 1, 0), 14799077174558262809791037440),
  ((0, 0, 5, 0, 0), 2267051753962961933558611968),
  ((0, 1, 0, 0, 4), 13166837030381838687251988480),
  ((0, 1, 0, 1, 3), 76579093875768125183911526400),
  ((0, 1, 0, 2, 2), 123027166984182406517106933760),
  ((0, 1, 0, 3, 1), 81833903221947390783588925440),
  ((0, 1, 0, 4, 0), 15282256205792164289424916480),
  ((0, 1, 1, 0, 3), 76579093875768125183911526400),
  ((0, 1, 1, 1, 2), 246054333968364813034213867520),
  ((0, 1, 1, 2, 1), 245501709665842172350766776320),
  ((0, 1, 1, 3, 0), 61129024823168657157699665920),
  ((0, 1, 2, 0, 2), 114352236453785618868747632640),
  ((0, 1, 2, 1, 1), 240645086974891311199168757760),
  ((0, 1, 2, 2, 0), 89718183790985823195297218560),
  ((0, 1, 3, 0, 1), 76977280530996529631990906880),
  ((0, 1, 3, 1, 0), 57178317935634332075195105280),
  ((0, 1, 4, 0, 0), 12304214267288477415170375680),
  ((0, 2, 0, 0, 3), 41276096805503931108787486720),
  ((0, 2, 0, 1, 2), 112849040370375955413204992000),
  ((0, 2, 0, 2, 1), 96324479620632535794995691520),
  ((0, 2, 0, 3, 0), 19416287620719371799798743040),
  ((0, 2, 1, 0, 2), 112849040370375955413204992000),
  ((0, 2, 1, 1, 1), 192648959241265071589991383040),
  ((0, 2, 1, 2, 0), 58248862862158115399396229120),
  ((0, 2, 2, 0, 1), 102683541678322312531756974080),
  ((0, 2, 2, 1, 0), 58585217840255708572690677760),
  ((0, 2, 3, 0, 0), 19752642598816964973093191680),
  ((0, 3, 0, 0, 2), 28374977836261198711635312640),
  ((0, 3, 0, 1, 1), 39995137412446841638748160000),
  ((0, 3, 0, 2, 0), 8930384710242599568492462080),
  ((0, 3, 1, 0, 1), 39995137412446841638748160000),
  ((0, 3, 1, 1, 0), 17860769420485199136984924160),
  ((0, 3, 2, 0, 0), 7651643667946132478435000320),
  ((0, 4, 0, 0, 1), 4174533325199013790445731840),
  ((0, 4, 0, 1, 0), 1971000812146425375752192000),
  ((0, 4, 1, 0, 0), 1971000812146425375752192000),
  ((0, 5, 0, 0, 0), 1034471339143424971601084416),
  ((1, 0, 0, 0, 4), 12765795411038254345633136640),
  ((1, 0, 0, 1, 3), 78327960207309134546620907520),
  ((1, 0, 0, 2, 2), 130292921702612795793814323200),
  ((1, 0, 0, 3, 1), 88914973818386692543998853120),
  ((1, 0, 0, 4, 0), 17132485930603299949342883840),
  ((1, 0, 1, 0, 3), 78327960207309134546620907520),
  ((1, 0, 1, 1, 2), 260585843405225591587628646400),
  ((1, 0, 1, 2, 1), 266744921455160077631996559360),
  ((1, 0, 1, 3, 0), 68529943722413199797371535360),
  ((1, 0, 2, 0, 2), 121194430774613847505455022080),
  ((1, 0, 2, 1, 1), 260995083692789455840398540800),
  ((1, 0, 2, 2, 0), 100349293779632948194805022720),
  ((1, 0, 3, 0, 1), 83165136056016070752400834560),
  ((1, 0, 3, 1, 0), 63638700114439496794866974720),
  ((1, 0, 4, 0, 0), 13683561945477835155088343040),
  ((1, 1, 0, 0, 3), 85543580181948186309469143040),
  ((1, 1, 0, 1, 2), 244292935705021865125111398400),
  ((1, 1, 0, 2, 1), 216664683997971559599036170240),
  ((1, 1, 0, 3, 0), 45719068539711636238531297280),
  ((1, 1, 1, 0, 2), 244292935705021865125111398400),
  ((1, 1, 1, 1, 1), 433329367995943119198072340480),
  ((1, 1, 1, 2, 0), 137157205619134908715593891840),
  ((1, 1, 2, 0, 1), 228419550028073417072558735360),
  ((1, 1, 2, 1, 0), 136820563213836959702182789120),
  ((1, 1, 3, 0, 0), 45382426134413687225120194560),
  ((1, 2, 0, 0, 2), 96242174428045816295766097920),
  ((1, 2, 0, 1, 1), 144875374335586200075632640000),
  ((1, 2, 0, 2, 0), 33953236788046542057756426240),
  ((1, 2, 1, 0, 1), 144875374335586200075632640000),
  ((1, 2, 1, 1, 0), 67906473576093084115512852480),
  ((1, 2, 2, 0, 0), 29577315973481605427584040960),
  ((1, 3, 0, 0, 1), 24157930791602559454134927360),
  ((1, 3, 0, 1, 0), 7978164857693273239584768000),
  ((1, 3, 1, 0, 0), 7978164857693273239584768000),
  ((1, 4, 0, 0, 0), 3020795625668628013205422080),
  ((2, 0, 0, 0, 3), 44375982417708844859533557760),
  ((2, 0, 0, 1, 2), 131694562857473874743745576960),
  ((2, 0, 0, 2, 1), 120709342697403959123063603200),
  ((2, 0, 0, 3, 0), 26588935447140754288824811520),
  ((2, 0, 1, 0, 2), 131694562857473874743745576960),
  ((2, 0, 1, 1, 1), 241418685394807918246127206400),
  ((2, 0, 1, 2, 0), 79766806341422262866474434560),
  ((2, 0, 2, 0, 1), 126116895638753593779824885760),
  ((2, 0, 2, 1, 0), 79105404505363752359768883200),
  ((2, 0, 3, 0, 0), 25927533611082243782119260160),
  ((2, 1, 0, 0, 2), 107652095535175537703748894720),
  ((2, 1, 0, 1, 1), 170924249732490839087434956800),
  ((2, 1, 0, 2, 0), 42531955573047890791565885440),
  ((2, 1, 1, 0, 1), 170924249732490839087434956800),
  ((2, 1, 1, 1, 0), 85063911146095781583131770880),
  ((2, 1, 2, 0, 0), 37628086039744972721393500160),
  ((2, 2, 0, 0, 1), 48386169862535290545021911040),
  ((2, 2, 0, 1, 0), 14433109645997820621094912000),
  ((2, 2, 1, 0, 0), 14433109645997820621094912000),
  ((2, 3, 0, 0, 0), 2992866098353285546282844160),
  ((3, 0, 0, 0, 2), 39771661032470513755011153920),
  ((3, 0, 0, 1, 1), 65991693670979867842686484480),
  ((3, 0, 0, 2, 0), 17454919252179964903030784000),
  ((3, 0, 1, 0, 1), 65991693670979867842686484480),
  ((3, 0, 1, 1, 0), 34909838504359929806061568000),
  ((3, 0, 2, 0, 0), 15648191135745385812973322240),
  ((3, 1, 0, 0, 1), 40917769798105217002907893760),
  ((3, 1, 0, 1, 0), 12650638446366135357223731200),
  ((3, 1, 1, 0, 0), 12650638446366135357223731200),
  ((3, 2, 0, 0, 0), 1072529638798157049663324160),
  ((4, 0, 0, 0, 1), 12516706159013063126490808320),
  ((4, 0, 0, 1, 0), 4228284685481334404378787840),
  ((4, 0, 1, 0, 0), 4228284685481334404378787840),
  ((4, 1, 0, 0, 0), 82766506011613579213537280),
  ((5, 0, 0, 0, 0), 16684045472708362253631488)
]


private theorem polynomial34_degree : ∀ t ∈ polynomial34, degree t.1 = 5 := by decide +kernel

private theorem polynomial34_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial34 x :=
  eval_nonnegative polynomial34 (by decide +kernel) x hx


private theorem polynomial32_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial32) x = eval polynomial33 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial32) polynomial33
    (splitRaw_homogeneous polynomial32 0 1 (by decide) polynomial32_degree)
    polynomial33_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial32_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial32) x = eval polynomial34 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial32) polynomial34
    (splitRaw_homogeneous polynomial32 1 0 (by decide) polynomial32_degree)
    polynomial34_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial32_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial32 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial32
    (summed_exponents_le_five polynomial32_degree (by decide))
    (summed_exponents_le_five polynomial32_degree (by decide))
    (fun z hz => (polynomial32_split_0_1 z).symm ▸ polynomial33_nonnegative z hz)
    (fun z hz => (polynomial32_split_1_0 z).symm ▸ polynomial34_nonnegative z hz) x hx


private theorem polynomial30_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial30) x = eval polynomial31 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial30) polynomial31
    (splitRaw_homogeneous polynomial30 0 1 (by decide) polynomial30_degree)
    polynomial31_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial30_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial30) x = eval polynomial32 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial30) polynomial32
    (splitRaw_homogeneous polynomial30 1 0 (by decide) polynomial30_degree)
    polynomial32_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial30_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial30 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial30
    (summed_exponents_le_five polynomial30_degree (by decide))
    (summed_exponents_le_five polynomial30_degree (by decide))
    (fun z hz => (polynomial30_split_0_1 z).symm ▸ polynomial31_nonnegative z hz)
    (fun z hz => (polynomial30_split_1_0 z).symm ▸ polynomial32_nonnegative z hz) x hx


private noncomputable def polynomial35 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 15991376938604017011916800),
  ((0, 0, 0, 2, 3), 32497668654001382364282880),
  ((0, 0, 0, 3, 2), 33174818049628402079498240),
  ((0, 0, 0, 4, 1), 20532651460306975095521280),
  ((0, 0, 0, 5, 0), 4660753841439589101731840),
  ((0, 0, 1, 0, 4), 14424808113043140677468160),
  ((0, 0, 1, 1, 3), 66973251730431259390771200),
  ((0, 0, 1, 2, 2), 111206289556869068231802880),
  ((0, 0, 1, 3, 1), 93481357600498635044290560),
  ((0, 0, 1, 4, 0), 26507579956441549174210560),
  ((0, 0, 2, 0, 3), 34707880950553944124293120),
  ((0, 0, 2, 1, 2), 115141226968357931518525440),
  ((0, 0, 2, 2, 1), 142940025698992655853158400),
  ((0, 0, 2, 3, 0), 53045894691164772777328640),
  ((0, 0, 3, 0, 2), 33143829839772920850677760),
  ((0, 0, 3, 1, 1), 79868607586068617924444160),
  ((0, 0, 3, 2, 0), 42943719393854969788497920),
  ((0, 0, 4, 0, 1), 17319561211995952911482880),
  ((0, 0, 4, 1, 0), 16888613361160203324620800),
  ((0, 0, 5, 0, 0), 2213917728479455013240832),
  ((0, 1, 0, 0, 4), 14424808113043140677468160),
  ((0, 1, 0, 1, 3), 66973251730431259390771200),
  ((0, 1, 0, 2, 2), 111206289556869068231802880),
  ((0, 1, 0, 3, 1), 93481357600498635044290560),
  ((0, 1, 0, 4, 0), 26507579956441549174210560),
  ((0, 1, 1, 0, 3), 70878761546743034570342400),
  ((0, 1, 1, 1, 2), 241289584086155062002319360),
  ((0, 1, 1, 2, 1), 302036691642764030671585280),
  ((0, 1, 1, 3, 0), 112742654523434771876413440),
  ((0, 1, 2, 0, 2), 113406666440128974972518400),
  ((0, 1, 2, 1, 1), 277668097277673318614302720),
  ((0, 1, 2, 2, 0), 151583878563484881785978880),
  ((0, 1, 3, 0, 1), 77520866552309958196592640),
  ((0, 1, 3, 1, 0), 79492230464965679849144320),
  ((0, 1, 4, 0, 0), 14452223803279553525186560),
  ((0, 2, 0, 0, 3), 35439380773371517285171200),
  ((0, 2, 0, 1, 2), 120644792043077531001159680),
  ((0, 2, 0, 2, 1), 151018345821382015335792640),
  ((0, 2, 0, 3, 0), 56371327261717385938206720),
  ((0, 2, 1, 0, 2), 120394254900534081182760960),
  ((0, 2, 1, 1, 1), 296699234537407051034787840),
  ((0, 2, 1, 2, 0), 162960238754444867996221440),
  ((0, 2, 2, 0, 1), 128168266256647653676810240),
  ((0, 2, 2, 1, 0), 134801289741564676155637760),
  ((0, 2, 3, 0, 0), 33832607893495895566581760),
  ((0, 3, 0, 0, 2), 40131418300178027060920320),
  ((0, 3, 0, 1, 1), 98899744845802350344929280),
  ((0, 3, 0, 2, 0), 54320079584814955998740480),
  ((0, 3, 1, 0, 1), 89407832980492674578513920),
  ((0, 3, 1, 1, 0), 95055174509081836231065600),
  ((0, 3, 2, 0, 0), 37069450599991544853299200),
  ((0, 4, 0, 0, 1), 22351958245123168644628480),
  ((0, 4, 0, 1, 0), 23763793627270459057766400),
  ((0, 4, 1, 0, 0), 19343935976619684748328960),
  ((0, 5, 0, 0, 0), 3868787195323936949665792),
  ((1, 0, 0, 0, 4), 11291670461921388008570880),
  ((1, 0, 0, 1, 3), 70929080575288248715182080),
  ((1, 0, 0, 2, 2), 134569960372836792218419200),
  ((1, 0, 0, 3, 1), 116182861119040104368701440),
  ((1, 0, 0, 4, 0), 32915201454928756505313280),
  ((1, 0, 1, 0, 3), 81615780470636877572997120),
  ((1, 0, 1, 1, 2), 301057854329867311010283520),
  ((1, 0, 1, 2, 1), 377535209814857719679549440),
  ((1, 0, 1, 3, 0), 139469054200982374879068160),
  ((1, 0, 2, 0, 2), 138399427477635286538649600),
  ((1, 0, 2, 1, 1), 338391794580671861746565120),
  ((1, 0, 2, 2, 0), 182493236559649753352110080),
  ((1, 0, 3, 0, 1), 99344436163158880970342400),
  ((1, 0, 3, 1, 0), 100611176129840842622894080),
  ((1, 0, 4, 0, 0), 17403911113326082397306880),
  ((1, 1, 0, 0, 3), 81615780470636877572997120),
  ((1, 1, 0, 1, 2), 301057854329867311010283520),
  ((1, 1, 0, 2, 1), 377535209814857719679549440),
  ((1, 1, 0, 3, 0), 139469054200982374879068160),
  ((1, 1, 1, 0, 2), 297051144253718678953000960),
  ((1, 1, 1, 1, 1), 727025889410422975244533760),
  ((1, 1, 1, 2, 0), 393680462253323932579921920),
  ((1, 1, 2, 0, 1), 314497142428206923597742080),
  ((1, 1, 2, 1, 0), 325390184734847368555397120),
  ((1, 1, 3, 0, 0), 81074068994975577103400960),
  ((1, 2, 0, 0, 2), 148525572126859339476500480),
  ((1, 2, 0, 1, 1), 363512944705211487622266880),
  ((1, 2, 0, 2, 0), 196840231126661966289960960),
  ((1, 2, 1, 0, 1), 322729059397572063941099520),
  ((1, 2, 1, 1, 0), 337168512907509788898754560),
  ((1, 2, 2, 0, 0), 129143187251537424993484800),
  ((1, 3, 0, 0, 1), 107576353132524021313699840),
  ((1, 3, 0, 1, 0), 112389504302503262966251520),
  ((1, 3, 1, 0, 0), 88606152754049636441784320),
  ((1, 4, 0, 0, 0), 22151538188512409110446080),
  ((2, 0, 0, 0, 3), 53689089599119787126947840),
  ((2, 0, 0, 1, 2), 198957555973286180526489600),
  ((2, 0, 0, 2, 1), 241989191732334344861122560),
  ((2, 0, 0, 3, 0), 87519073193416375779983360),
  ((2, 0, 1, 0, 2), 186756973235061731559997440),
  ((2, 0, 1, 1, 1), 444850239523574671789260800),
  ((2, 0, 1, 2, 0), 235959656988630758373457920),
  ((2, 0, 2, 0, 1), 196276957996169246476861440),
  ((2, 0, 2, 1, 0), 198657398298094908955688960),
  ((2, 0, 3, 0, 0), 46899616751664393135063040),
  ((2, 1, 0, 0, 2), 186756973235061731559997440),
  ((2, 1, 0, 1, 1), 444850239523574671789260800),
  ((2, 1, 0, 2, 0), 235959656988630758373457920),
  ((2, 1, 1, 0, 1), 387292171422846587764736000),
  ((2, 1, 1, 1, 0), 395489074517424312722391040),
  ((2, 1, 2, 0, 0), 147565111408279197738598400),
  ((2, 2, 0, 0, 1), 193646085711423293882368000),
  ((2, 2, 0, 1, 0), 197744537258712156361195520),
  ((2, 2, 1, 0, 0), 150998241984922206905303040),
  ((2, 3, 0, 0, 0), 50332747328307402301767680),
  ((3, 0, 0, 0, 2), 74882420136996183568547840),
  ((3, 0, 0, 1, 1), 173463340634229063360184320),
  ((3, 0, 0, 2, 0), 90127027988166232506368000),
  ((3, 0, 1, 0, 1), 151122239968935297081671680),
  ((3, 0, 1, 1, 0), 150656597494800618734223360),
  ((3, 0, 2, 0, 0), 52270604287830292850278400),
  ((3, 1, 0, 0, 1), 151122239968935297081671680),
  ((3, 1, 0, 1, 0), 150656597494800618734223360),
  ((3, 1, 1, 0, 0), 110892777004578752985825280),
  ((3, 2, 0, 0, 0), 55446388502289376492912640),
  ((4, 0, 0, 0, 1), 43705185082292998326190080),
  ((4, 0, 0, 1, 0), 42537612423685088739328000),
  ((4, 0, 1, 0, 0), 29194675739840560480911360),
  ((4, 1, 0, 0, 0), 29194675739840560480911360),
  ((5, 0, 0, 0, 0), 5605420616246530178809856)
]


private theorem polynomial35_degree : ∀ t ∈ polynomial35, degree t.1 = 5 := by decide +kernel

private theorem polynomial35_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial35 x :=
  eval_nonnegative polynomial35 (by decide +kernel) x hx


private theorem polynomial29_split_1_3 (x : Point) :
    eval (splitRaw 1 3 polynomial29) x = eval polynomial30 x :=
  eval_eq_of_pack (splitRaw 1 3 polynomial29) polynomial30
    (splitRaw_homogeneous polynomial29 1 3 (by decide) polynomial29_degree)
    polynomial30_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial29_split_3_1 (x : Point) :
    eval (splitRaw 3 1 polynomial29) x = eval polynomial35 x :=
  eval_eq_of_pack (splitRaw 3 1 polynomial29) polynomial35
    (splitRaw_homogeneous polynomial29 3 1 (by decide) polynomial29_degree)
    polynomial35_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial29_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial29 x := by
  exact splitRaw_nonnegative 1 3 (by decide) polynomial29
    (summed_exponents_le_five polynomial29_degree (by decide))
    (summed_exponents_le_five polynomial29_degree (by decide))
    (fun z hz => (polynomial29_split_1_3 z).symm ▸ polynomial30_nonnegative z hz)
    (fun z hz => (polynomial29_split_3_1 z).symm ▸ polynomial35_nonnegative z hz) x hx


private theorem polynomial27_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial27) x = eval polynomial28 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial27) polynomial28
    (splitRaw_homogeneous polynomial27 0 1 (by decide) polynomial27_degree)
    polynomial28_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial27_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial27) x = eval polynomial29 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial27) polynomial29
    (splitRaw_homogeneous polynomial27 1 0 (by decide) polynomial27_degree)
    polynomial29_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial27_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial27 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial27
    (summed_exponents_le_five polynomial27_degree (by decide))
    (summed_exponents_le_five polynomial27_degree (by decide))
    (fun z hz => (polynomial27_split_0_1 z).symm ▸ polynomial28_nonnegative z hz)
    (fun z hz => (polynomial27_split_1_0 z).symm ▸ polynomial29_nonnegative z hz) x hx


private noncomputable def polynomial36 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 15616579041605485363200),
  ((0, 0, 0, 2, 3), 31736004544923224965120),
  ((0, 0, 0, 3, 2), 32397283251590236405760),
  ((0, 0, 0, 4, 1), 20051417441706030366720),
  ((0, 0, 0, 5, 0), 4551517423280848732160),
  ((0, 0, 1, 0, 4), 18676283779029071953920),
  ((0, 0, 1, 1, 3), 59608894983540796293120),
  ((0, 0, 1, 2, 2), 74375764973552228761600),
  ((0, 0, 1, 3, 1), 58036232736998467829760),
  ((0, 0, 1, 4, 0), 16500144246787830251520),
  ((0, 0, 2, 0, 3), 31637725192295853588480),
  ((0, 0, 2, 1, 2), 42796660966648595087360),
  ((0, 0, 2, 2, 1), 29464966145634068070400),
  ((0, 0, 2, 3, 0), 8565659982261115944960),
  ((0, 0, 3, 0, 2), 20208040460771272949760),
  ((0, 0, 3, 1, 1), 2710340071266194554880),
  ((0, 0, 3, 2, 0), -9382766956730476134400),
  ((0, 0, 4, 0, 1), 35009143603911652802560),
  ((0, 0, 4, 1, 0), 22390876389009866096640),
  ((0, 0, 5, 0, 0), 31497801312212975878144),
  ((0, 1, 0, 0, 4), 12556874304181898772480),
  ((0, 1, 0, 1, 3), 67335123196152103567360),
  ((0, 1, 0, 2, 2), 120007934535989189672960),
  ((0, 1, 0, 3, 1), 102375106796649775104000),
  ((0, 1, 0, 4, 0), 29015029986020657070080),
  ((0, 1, 1, 0, 3), 44512654850965304770560),
  ((0, 1, 1, 1, 2), 125916533668417982955520),
  ((0, 1, 1, 2, 1), 163063712218388928921600),
  ((0, 1, 1, 3, 0), 62909950094895829483520),
  ((0, 1, 2, 0, 2), -9319853643590370590720),
  ((0, 1, 2, 1, 1), -42233789148089795215360),
  ((0, 1, 2, 2, 0), -27257019207455617843200),
  ((0, 1, 3, 0, 1), -34995400779010156789760),
  ((0, 1, 3, 1, 0), -60353061172697303613440),
  ((0, 1, 4, 0, 0), 9772609174108079390720),
  ((0, 2, 0, 0, 3), 39363953404907160862720),
  ((0, 2, 0, 1, 2), 134061000091522516910080),
  ((0, 2, 0, 2, 1), 162481588324587989893120),
  ((0, 2, 0, 3, 0), 58625202939192423219200),
  ((0, 2, 1, 0, 2), 49243183019514611630080),
  ((0, 2, 1, 1, 1), 115913709760200169226240),
  ((0, 2, 1, 2, 0), 60107217747489364377600),
  ((0, 2, 2, 0, 1), 36257976997581537935360),
  ((0, 2, 2, 1, 0), 15619176283530817699840),
  ((0, 2, 3, 0, 0), 92134914973232990781440),
  ((0, 3, 0, 0, 2), 27060487591038893424640),
  ((0, 3, 0, 1, 1), 60360089801881435504640),
  ((0, 3, 0, 2, 0), 28894658789857144340480),
  ((0, 3, 1, 0, 1), 3446351621289819504640),
  ((0, 3, 1, 1, 0), -9307907597357327319040),
  ((0, 3, 2, 0, 0), 33481739763267340861440),
  ((0, 4, 0, 0, 1), 3981145215224279203840),
  ((0, 4, 0, 1, 0), -1173358031677507502080),
  ((0, 4, 1, 0, 0), 15241750229800892497920),
  ((0, 5, 0, 0, 0), 986548747199463817216),
  ((1, 0, 0, 0, 4), 14086726672893692067840),
  ((1, 0, 0, 1, 3), 65403566142999276748800),
  ((1, 0, 0, 2, 2), 108599892145379949445120),
  ((1, 0, 0, 3, 1), 91290388281736948285440),
  ((1, 0, 0, 4, 0), 25886308551212450365440),
  ((1, 0, 1, 0, 3), 49203353734371905372160),
  ((1, 0, 1, 1, 2), 115835730734637784760320),
  ((1, 0, 1, 2, 1), 137030267236608730726400),
  ((1, 0, 1, 3, 0), 51465292562302430085120),
  ((1, 0, 2, 0, 2), 8166140112885676769280),
  ((1, 0, 2, 1, 1), -29642586807617700495360),
  ((1, 0, 2, 2, 0), -27479839623139570483200),
  ((1, 0, 3, 0, 1), 8762593019654035210240),
  ((1, 0, 3, 1, 0), -22873919490513111613440),
  ((1, 0, 4, 0, 0), 46701708520847279390720),
  ((1, 1, 0, 0, 3), 73031515002983212646400),
  ((1, 1, 0, 1, 2), 254068934627511706583040),
  ((1, 1, 0, 2, 1), 316044248519562652549120),
  ((1, 1, 0, 3, 0), 116655262911233737359360),
  ((1, 1, 1, 0, 2), 79109216079932146319360),
  ((1, 1, 1, 1, 1), 193408538093086184570880),
  ((1, 1, 1, 2, 0), 104564241834121651814400),
  ((1, 1, 2, 0, 1), -41031497589966273249280),
  ((1, 1, 2, 1, 0), -82788198635347713720320),
  ((1, 1, 3, 0, 0), 12984705877532349562880),
  ((1, 2, 0, 0, 2), 107621231432319598592000),
  ((1, 2, 0, 1, 1), 253021723027410143150080),
  ((1, 2, 0, 2, 0), 131279792593574351339520),
  ((1, 2, 1, 0, 1), 87384278955443691192320),
  ((1, 2, 1, 1, 0), 63345571054382250721280),
  ((1, 2, 2, 0, 0), 91702678837115297464320),
  ((1, 3, 0, 0, 1), 38142335331389276160000),
  ((1, 3, 0, 1, 0), 26547942726502129336320),
  ((1, 3, 1, 0, 0), 20951536703432325857280),
  ((1, 4, 0, 0, 0), 1879692852159905792000),
  ((2, 0, 0, 0, 3), 33894414990775336058880),
  ((2, 0, 0, 1, 2), 112442604461287042498560),
  ((2, 0, 0, 2, 1), 139589868846672515481600),
  ((2, 0, 0, 3, 0), 51802631534340598415360),
  ((2, 0, 1, 0, 2), 32945537104752900833280),
  ((2, 0, 1, 1, 1), 70199413586356747632640),
  ((2, 0, 1, 2, 0), 35845621384087653580800),
  ((2, 0, 2, 0, 1), -20747328276627209584640),
  ((2, 0, 2, 1, 0), -47242315194837929820160),
  ((2, 0, 3, 0, 0), 11346334494945118781440),
  ((2, 1, 0, 0, 2), 109054790929589861744640),
  ((2, 1, 0, 1, 1), 263140764802110669455360),
  ((2, 1, 0, 2, 0), 140654368216284614492160),
  ((2, 1, 1, 0, 1), 68737856347946373611520),
  ((2, 1, 1, 1, 0), 49813474340004933140480),
  ((2, 1, 2, 0, 0), -3341290506828833095680),
  ((2, 2, 0, 0, 1), 97926656416246712238080),
  ((2, 2, 0, 1, 0), 89850907017395992002560),
  ((2, 2, 1, 0, 0), 40609211761396149125120),
  ((2, 3, 0, 0, 0), 7297176044412739256320),
  ((3, 0, 0, 0, 2), 32367021327903243018240),
  ((3, 0, 0, 1, 1), 77996687095770134691840),
  ((3, 0, 0, 2, 0), 41937225970561493934080),
  ((3, 0, 1, 0, 1), 14688225476758945136640),
  ((3, 0, 1, 1, 0), 6819899191231798312960),
  ((3, 0, 2, 0, 0), -9731407604007564738560),
  ((3, 1, 0, 0, 1), 73411255389210252410880),
  ((3, 1, 0, 1, 0), 71383810685763105587200),
  ((3, 1, 1, 0, 0), 11359502264438468116480),
  ((3, 2, 0, 0, 0), 18837587927643742535680),
  ((4, 0, 0, 0, 1), 16913633996089797765120),
  ((4, 0, 0, 1, 0), 16492786485508011059200),
  ((4, 0, 1, 0, 0), -637510445760459898880),
  ((4, 1, 0, 0, 0), 11734213130272366919680),
  ((5, 0, 0, 0, 0), 2162029031718217786368)
]


private theorem polynomial36_degree : ∀ t ∈ polynomial36, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial37 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 548685805130152917073920),
  ((0, 0, 0, 2, 3), 983860997766078998773760),
  ((0, 0, 0, 3, 2), 679110998610249332817920),
  ((0, 0, 0, 4, 1), 290544199999032827248640),
  ((0, 0, 0, 5, 0), 74123232396822160769024),
  ((0, 0, 1, 0, 4), 597641080928930302525440),
  ((0, 0, 1, 1, 3), 1966149525890120055521280),
  ((0, 0, 1, 2, 2), 1764745666313305902284800),
  ((0, 0, 1, 3, 1), 1060535038630847195381760),
  ((0, 0, 1, 4, 0), 505071350916445955031040),
  ((0, 0, 2, 0, 3), 1012407206153467314831360),
  ((0, 0, 2, 1, 2), 1654732517583398622986240),
  ((0, 0, 2, 2, 1), 1981206783863220548403200),
  ((0, 0, 2, 3, 0), 1718962522273034571612160),
  ((0, 0, 3, 0, 2), 646657294744680734392320),
  ((0, 0, 3, 1, 1), 2283950631790604892241920),
  ((0, 0, 3, 2, 0), 3161270013771509976268800),
  ((0, 0, 4, 0, 1), 1120292595325172889681920),
  ((0, 0, 4, 1, 0), 2878078127201195927797760),
  ((0, 0, 5, 0, 0), 1007929641990815228100608),
  ((0, 1, 0, 0, 4), 401819977733820760719360),
  ((0, 1, 0, 1, 3), 1789564448753878533406720),
  ((0, 1, 0, 2, 2), 1892836916486534416302080),
  ((0, 1, 0, 3, 1), 752838516351755008081920),
  ((0, 1, 0, 4, 0), 28175017749743288975360),
  ((0, 1, 1, 0, 3), 1424404955230889752657920),
  ((0, 1, 1, 1, 2), 1716429222099795868385280),
  ((0, 1, 1, 2, 1), -211120547318569055027200),
  ((0, 1, 1, 3, 0), -534291340566699997921280),
  ((0, 1, 2, 0, 2), -298235316594891858903040),
  ((0, 1, 2, 1, 1), -2355519863761924249354240),
  ((0, 1, 2, 2, 0), -1197444381447192418713600),
  ((0, 1, 3, 0, 1), -1119852824928325017272320),
  ((0, 1, 3, 1, 0), -340201991620239776808960),
  ((0, 1, 4, 0, 0), 312723493571458540503040),
  ((0, 2, 0, 0, 3), 1259646508957029147607040),
  ((0, 2, 0, 1, 2), 2932866929776594056642560),
  ((0, 2, 0, 2, 1), 2517226200658957576437760),
  ((0, 2, 0, 3, 0), 905946047773782384312320),
  ((0, 2, 1, 0, 2), 1575781856624467572162560),
  ((0, 2, 1, 1, 1), 3014874620085811921551360),
  ((0, 2, 1, 2, 0), 2942002521873999776972800),
  ((0, 2, 2, 0, 1), 1160255263922609213931520),
  ((0, 2, 2, 1, 0), 4672382739251676640706560),
  ((0, 2, 3, 0, 0), 2948317279143455705006080),
  ((0, 3, 0, 0, 2), 865935602913244589588480),
  ((0, 3, 0, 1, 1), 1020903062770740080148480),
  ((0, 3, 0, 2, 0), 424547927646137263063040),
  ((0, 3, 1, 0, 1), 110283251881274224148480),
  ((0, 3, 1, 1, 0), 922489150866837670461440),
  ((0, 3, 2, 0, 0), 1071415672424554907566080),
  ((0, 4, 0, 0, 1), 127396646887176934522880),
  ((0, 4, 0, 1, 0), 225094275169974159933440),
  ((0, 4, 1, 0, 0), 487736007353628559933440),
  ((0, 5, 0, 0, 0), 31569559910382842150912),
  ((1, 0, 0, 0, 4), 450775253532598146170880),
  ((1, 0, 0, 1, 3), 1833710718037938913935360),
  ((1, 0, 0, 2, 2), 1860814103943227287797760),
  ((1, 0, 0, 3, 1), 829762646921528054906880),
  ((1, 0, 0, 4, 0), 147399101041418955489280),
  ((1, 0, 1, 0, 3), 1574507319499900971909120),
  ((1, 0, 1, 1, 2), 2114688175366546212782080),
  ((1, 0, 1, 2, 1), 832262981442683482931200),
  ((1, 0, 1, 3, 0), 458762755711492287365120),
  ((1, 0, 2, 0, 2), 261316483612341656616960),
  ((1, 0, 2, 1, 1), -53676923978489517834240),
  ((1, 0, 2, 2, 0), 1472869224243238168166400),
  ((1, 0, 3, 0, 1), 280402976628929126727680),
  ((1, 0, 3, 1, 0), 2622926633486016095191040),
  ((1, 0, 4, 0, 0), 1494454672667112940503040),
  ((1, 1, 0, 0, 3), 2337008480095462804684800),
  ((1, 1, 0, 1, 2), 5330850411319101646438400),
  ((1, 1, 0, 2, 1), 3747370312181460510965760),
  ((1, 1, 0, 3, 0), 605664047950160100065280),
  ((1, 1, 1, 0, 2), 2531494914557828682219520),
  ((1, 1, 1, 1, 1), 1781528686610458209157120),
  ((1, 1, 1, 2, 0), -176464302431813815500800),
  ((1, 1, 2, 0, 1), -1313007922878920743976960),
  ((1, 1, 2, 1, 0), -701345296044010640506880),
  ((1, 1, 3, 0, 0), 415510588081035186012160),
  ((1, 2, 0, 0, 2), 3443879405834227154944000),
  ((1, 2, 0, 1, 1), 5446496031725661349478400),
  ((1, 2, 0, 2, 0), 2290624339880575196200960),
  ((1, 2, 1, 0, 1), 2796296926574198118154240),
  ((1, 2, 1, 1, 0), 3948014859657805530398720),
  ((1, 2, 2, 0, 0), 2934485722787689518858240),
  ((1, 3, 0, 0, 1), 1220554730604456837120000),
  ((1, 3, 0, 1, 0), 759991670878951283097600),
  ((1, 3, 1, 0, 0), 670449174509834427432960),
  ((1, 4, 0, 0, 0), 60150171269116985344000),
  ((2, 0, 0, 0, 3), 1084621279704810753884160),
  ((2, 0, 0, 1, 2), 2326210265056639093309440),
  ((2, 0, 0, 2, 1), 1512335633251216428236800),
  ((2, 0, 0, 3, 0), 207009088874141763829760),
  ((2, 0, 1, 0, 2), 1054257187352092826664960),
  ((2, 0, 1, 1, 1), 459276112529637255413760),
  ((2, 0, 1, 2, 0), -196800044166022797721600),
  ((2, 0, 2, 0, 1), -663914504852070706708480),
  ((2, 0, 2, 1, 0), -211252987360041175613440),
  ((2, 0, 3, 0, 0), 363082703838243801006080),
  ((2, 1, 0, 0, 2), 3489753309746875575828480),
  ((2, 1, 0, 1, 1), 5310057938400912689070080),
  ((2, 1, 0, 2, 0), 1497012416395685716295680),
  ((2, 1, 1, 0, 1), 2199611403134283955568640),
  ((2, 1, 1, 1, 0), 690094293221556271185920),
  ((2, 1, 2, 0, 0), -106921296218522659061760),
  ((2, 2, 0, 0, 1), 3133653005319894791618560),
  ((2, 2, 0, 1, 0), 2087361900460674258042880),
  ((2, 2, 1, 0, 0), 1299494776364676772003840),
  ((2, 3, 0, 0, 0), 233509633421207656202240),
  ((3, 0, 0, 0, 2), 1035744682492903776583680),
  ((3, 0, 0, 1, 1), 1482958601160465277255680),
  ((3, 0, 0, 2, 0), 312205740462285820067840),
  ((3, 0, 1, 0, 1), 470023215256286244372480),
  ((3, 0, 1, 1, 0), -202286656268533298626560),
  ((3, 0, 2, 0, 0), -311405043328242071633920),
  ((3, 1, 0, 0, 1), 2349160172454728077148160),
  ((3, 1, 0, 1, 0), 1323893007203225179258880),
  ((3, 1, 1, 0, 0), 363504072462030979727360),
  ((3, 2, 0, 0, 0), 602802813684599761141760),
  ((4, 0, 0, 0, 1), 541236287874873528483840),
  ((4, 0, 0, 1, 0), 253684416635960818565120),
  ((4, 0, 1, 0, 0), -20400334264334716764160),
  ((4, 1, 0, 0, 0), 375494820168715741429760),
  ((5, 0, 0, 0, 0), 69184929014982969163776)
]


private theorem polynomial37_degree : ∀ t ∈ polynomial37, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial38 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 17557945764164893346365440),
  ((0, 0, 0, 2, 3), 31483551928514527960760320),
  ((0, 0, 0, 3, 2), 21731551955527978650173440),
  ((0, 0, 0, 4, 1), 9297414399969050471956480),
  ((0, 0, 0, 5, 0), 2371943436698309144608768),
  ((0, 0, 1, 0, 4), 15991376938604017011916800),
  ((0, 0, 1, 1, 3), 60091423594303977422848000),
  ((0, 0, 1, 2, 2), 58521321324797445097390080),
  ((0, 0, 1, 3, 1), 29013976879721635255418880),
  ((0, 0, 1, 4, 0), 8531941898659027904102400),
  ((0, 0, 2, 0, 3), 29571669362731089720770560),
  ((0, 0, 2, 1, 2), 50432229355678308384112640),
  ((0, 0, 2, 2, 1), 34298499497628872558510080),
  ((0, 0, 2, 3, 0), 16724937835840935664025600),
  ((0, 0, 3, 0, 2), 11160557750750004148961280),
  ((0, 0, 3, 1, 1), 15856833803540930578350080),
  ((0, 0, 3, 2, 0), 21321504327377818390364160),
  ((0, 0, 4, 0, 1), 2796749866175816490024960),
  ((0, 0, 4, 1, 0), 16715684601738889244180480),
  ((0, 0, 5, 0, 0), 5859691654394295783260160),
  ((0, 1, 0, 0, 4), 12858239287482264343019520),
  ((0, 1, 0, 1, 3), 57266062360124113069015040),
  ((0, 1, 0, 2, 2), 60570781327569101321666560),
  ((0, 1, 0, 3, 1), 24090832523256160258621440),
  ((0, 1, 0, 4, 0), 901600567991785247211520),
  ((0, 1, 1, 0, 3), 63099167570319168765952000),
  ((0, 1, 1, 1, 2), 121314609306447743706726400),
  ((0, 1, 1, 2, 1), 77173309663989537565573120),
  ((0, 1, 1, 3, 0), 20441612079693836331253760),
  ((0, 1, 2, 0, 2), 43609081643150216433500160),
  ((0, 1, 2, 1, 1), 53895508517775358673551360),
  ((0, 1, 2, 2, 0), 47681635561913751395368960),
  ((0, 1, 3, 0, 1), 8164376184437695284510720),
  ((0, 1, 3, 1, 0), 50689632160654092622888960),
  ((0, 1, 4, 0, 0), 23064793796196926247403520),
  ((0, 2, 0, 0, 3), 40308688286624932723425280),
  ((0, 2, 0, 1, 2), 93851741752851009812561920),
  ((0, 2, 0, 2, 1), 80551238421086642446008320),
  ((0, 2, 0, 3, 0), 28990273528761036297994240),
  ((0, 2, 1, 0, 2), 66777418645827221454848000),
  ((0, 2, 1, 1, 1), 97241340934368514591948800),
  ((0, 2, 1, 2, 0), 67450340876998585058590720),
  ((0, 2, 2, 0, 1), 18043879207115947948113920),
  ((0, 2, 2, 1, 0), 70323326742976276893532160),
  ((0, 2, 3, 0, 0), 37618703758570880835256320),
  ((0, 3, 0, 0, 2), 27709939293223826866831360),
  ((0, 3, 0, 1, 1), 32668898008663682564751360),
  ((0, 3, 0, 2, 0), 13585533684676392418017280),
  ((0, 3, 1, 0, 1), 9917917430879711395840000),
  ((0, 3, 1, 1, 0), 29165860024747748963123200),
  ((0, 3, 2, 0, 0), 26704442407543180550471680),
  ((0, 4, 0, 0, 1), 4076692700389661904732160),
  ((0, 4, 0, 1, 0), 7203016805439173117870080),
  ((0, 4, 1, 0, 0), 10329340910488684331008000),
  ((0, 5, 0, 0, 0), 1010225917132250948829184),
  ((1, 0, 0, 0, 4), 14424808113043140677468160),
  ((1, 0, 0, 1, 3), 58678742977214045245931520),
  ((1, 0, 0, 2, 2), 59546051326183273209528320),
  ((1, 0, 0, 3, 1), 26552404701488897757020160),
  ((1, 0, 0, 4, 0), 4716771233325406575656960),
  ((1, 0, 1, 0, 3), 62584252793525820425502720),
  ((1, 0, 1, 1, 2), 119128617386970365747527680),
  ((1, 0, 1, 2, 1), 73274132697986303902351360),
  ((1, 0, 1, 3, 0), 17030828858586438198886400),
  ((1, 0, 2, 0, 2), 49893526432035179950243840),
  ((1, 0, 2, 1, 1), 57394782354861040326410240),
  ((1, 0, 2, 2, 0), 28696234093535996390932480),
  ((1, 0, 3, 0, 1), 11936986843714653352099840),
  ((1, 0, 3, 1, 0), 26518351471915049072721920),
  ((1, 0, 4, 0, 0), 11150100658629578116300800),
  ((1, 1, 0, 0, 3), 74784271363054809749913600),
  ((1, 1, 0, 1, 2), 170587213162211252686028800),
  ((1, 1, 0, 2, 1), 119915849989806736350904320),
  ((1, 1, 0, 3, 0), 19381249534405123202088960),
  ((1, 1, 1, 0, 2), 150708059619620527873720320),
  ((1, 1, 1, 1, 1), 202792332000988494529822720),
  ((1, 1, 1, 2, 0), 70476550037269385230417920),
  ((1, 1, 2, 0, 1), 63530000976662768029532160),
  ((1, 1, 2, 1, 0), 75797275487267634156666880),
  ((1, 1, 3, 0, 0), 34145720969049541789614080),
  ((1, 2, 0, 0, 2), 110204140986695268958208000),
  ((1, 2, 0, 1, 1), 174287873015221163183308800),
  ((1, 2, 0, 2, 0), 73299978876178406278430720),
  ((1, 2, 1, 0, 1), 103327377894201098072227840),
  ((1, 2, 1, 1, 0), 99647837956714550075064320),
  ((1, 2, 2, 0, 0), 42453874191455157705768960),
  ((1, 3, 0, 0, 1), 39057751379342618787840000),
  ((1, 3, 0, 1, 0), 24319733468126441059123200),
  ((1, 3, 1, 0, 0), 14576797753380837900943360),
  ((1, 4, 0, 0, 0), 1924805480611743531008000),
  ((2, 0, 0, 0, 3), 34707880950553944124293120),
  ((2, 0, 0, 1, 2), 74438728481812450985902080),
  ((2, 0, 0, 2, 1), 48394740264038925703577600),
  ((2, 0, 0, 3, 0), 6624290843972536442552320),
  ((2, 0, 1, 0, 2), 72704167953583494439895040),
  ((2, 0, 1, 1, 1), 92309344814888799111741440),
  ((2, 0, 1, 2, 0), 20803397955674606697185280),
  ((2, 0, 2, 0, 1), 37354799228816864323829760),
  ((2, 0, 2, 1, 0), 20529625650577514828922880),
  ((2, 0, 3, 0, 0), 7156663269622422280601600),
  ((2, 1, 0, 0, 2), 111672105911900018426511360),
  ((2, 1, 0, 1, 1), 169921854028829206050242560),
  ((2, 1, 0, 2, 0), 47904397324661942921461760),
  ((2, 1, 1, 0, 1), 135470678620385176620892160),
  ((2, 1, 1, 1, 0), 77837089506286476596346880),
  ((2, 1, 2, 0, 0), 25540777254195630828421120),
  ((2, 2, 0, 0, 1), 100276896170236633331793920),
  ((2, 2, 0, 1, 0), 66795580814741576257372160),
  ((2, 2, 1, 0, 0), 32000378826052795849768960),
  ((2, 3, 0, 0, 0), 7472308269478644998471680),
  ((3, 0, 0, 0, 2), 33143829839772920850677760),
  ((3, 0, 0, 1, 1), 47454675237134888872181760),
  ((3, 0, 0, 2, 0), 9990583694793146242170880),
  ((3, 0, 1, 0, 1), 45106934203376229144330240),
  ((3, 0, 1, 1, 0), 17945701614955070090117120),
  ((3, 0, 2, 0, 0), 5239214742547109353881600),
  ((3, 1, 0, 0, 1), 75173125518551298468741120),
  ((3, 1, 0, 1, 0), 42364576230503205736284160),
  ((3, 1, 1, 0, 0), 25105755197299688032174080),
  ((3, 2, 0, 0, 0), 19289690037907192356536320),
  ((4, 0, 0, 0, 1), 17319561211995952911482880),
  ((4, 0, 0, 1, 0), 8117901332350746194083840),
  ((4, 0, 1, 0, 0), 5681511774470096394649600),
  ((4, 1, 0, 0, 0), 12015834245398903725752320),
  ((5, 0, 0, 0, 0), 2213917728479455013240832)
]


private theorem polynomial38_degree : ∀ t ∈ polynomial38, degree t.1 = 5 := by decide +kernel

private theorem polynomial38_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial38 x :=
  eval_nonnegative polynomial38 (by decide +kernel) x hx


private noncomputable def polynomial39 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 17557945764164893346365440),
  ((0, 0, 0, 2, 3), 31483551928514527960760320),
  ((0, 0, 0, 3, 2), 21731551955527978650173440),
  ((0, 0, 0, 4, 1), 9297414399969050471956480),
  ((0, 0, 0, 5, 0), 2371943436698309144608768),
  ((0, 0, 1, 0, 4), 19124514589725769680814080),
  ((0, 0, 1, 1, 3), 62916784828483841776680960),
  ((0, 0, 1, 2, 2), 56471861322025788873113600),
  ((0, 0, 1, 3, 1), 33937121236187110252216320),
  ((0, 0, 1, 4, 0), 16162283229326270560993280),
  ((0, 0, 2, 0, 3), 32397030596910954074603520),
  ((0, 0, 2, 1, 2), 52951440562668755935559680),
  ((0, 0, 2, 2, 1), 63398617083623057548902400),
  ((0, 0, 2, 3, 0), 55006800712737106291589120),
  ((0, 0, 3, 0, 2), 20693033431829783500554240),
  ((0, 0, 3, 1, 1), 73086420217299356551741440),
  ((0, 0, 3, 2, 0), 101160640440688319240601600),
  ((0, 0, 4, 0, 1), 35849363050405532469821440),
  ((0, 0, 4, 1, 0), 92098500070438269689528320),
  ((0, 0, 5, 0, 0), 32253748543706087299219456),
  ((0, 1, 0, 0, 4), 15991376938604017011916800),
  ((0, 1, 0, 1, 3), 60091423594303977422848000),
  ((0, 1, 0, 2, 2), 58521321324797445097390080),
  ((0, 1, 0, 3, 1), 29013976879721635255418880),
  ((0, 1, 0, 4, 0), 8531941898659027904102400),
  ((0, 1, 1, 0, 3), 55187509880605190117130240),
  ((0, 1, 1, 1, 2), 80414308116265489829724160),
  ((0, 1, 1, 2, 1), 60020688326525952668467200),
  ((0, 1, 1, 3, 0), 46458139263669906324848640),
  ((0, 1, 2, 0, 2), 26267785082226405508382720),
  ((0, 1, 2, 1, 1), 71941312505758246837944320),
  ((0, 1, 2, 2, 0), 132581850557877400161484800),
  ((0, 1, 3, 0, 1), 53781080901957864663285760),
  ((0, 1, 3, 1, 0), 178753768274952702950113280),
  ((0, 1, 4, 0, 0), 85637947256408554896097280),
  ((0, 2, 0, 0, 3), 29571669362731089720770560),
  ((0, 2, 0, 1, 2), 50432229355678308384112640),
  ((0, 2, 0, 2, 1), 34298499497628872558510080),
  ((0, 2, 0, 3, 0), 16724937835840935664025600),
  ((0, 2, 1, 0, 2), 23354264861349808460267520),
  ((0, 2, 1, 1, 1), 41245494303470224796549120),
  ((0, 2, 1, 2, 0), 80247390402353158946816000),
  ((0, 2, 2, 0, 1), 36179618888709372001648640),
  ((0, 2, 2, 1, 0), 167361964220785063016529920),
  ((0, 2, 3, 0, 0), 114228061386699537184194560),
  ((0, 3, 0, 0, 2), 11160557750750004148961280),
  ((0, 3, 0, 1, 1), 15856833803540930578350080),
  ((0, 3, 0, 2, 0), 21321504327377818390364160),
  ((0, 3, 1, 0, 1), 14209622744968836635688960),
  ((0, 3, 1, 1, 0), 83035844653257021330554880),
  ((0, 3, 2, 0, 0), 87488019564767302186434560),
  ((0, 4, 0, 0, 1), 2796749866175816490024960),
  ((0, 4, 0, 1, 0), 16715684601738889244180480),
  ((0, 4, 1, 0, 0), 35532122747746031585198080),
  ((0, 5, 0, 0, 0), 5859691654394295783260160),
  ((1, 0, 0, 0, 4), 14424808113043140677468160),
  ((1, 0, 0, 1, 3), 58678742977214045245931520),
  ((1, 0, 0, 2, 2), 59546051326183273209528320),
  ((1, 0, 0, 3, 1), 26552404701488897757020160),
  ((1, 0, 0, 4, 0), 4716771233325406575656960),
  ((1, 0, 1, 0, 3), 50384234223996831101091840),
  ((1, 0, 1, 1, 2), 67670021611729478809026560),
  ((1, 0, 1, 2, 1), 26632415406165871453798400),
  ((1, 0, 1, 3, 0), 14680408182767753195683840),
  ((1, 0, 2, 0, 2), 8362127475594933011742720),
  ((1, 0, 2, 1, 1), -1717661567311664570695680),
  ((1, 0, 2, 2, 0), 47131815175783621381324800),
  ((1, 0, 3, 0, 1), 8972895252125732055285760),
  ((1, 0, 3, 1, 0), 83933652271552515046113280),
  ((1, 0, 4, 0, 0), 47822549525347614096097280),
  ((1, 1, 0, 0, 3), 62584252793525820425502720),
  ((1, 1, 0, 1, 2), 119128617386970365747527680),
  ((1, 1, 0, 2, 1), 73274132697986303902351360),
  ((1, 1, 0, 3, 0), 17030828858586438198886400),
  ((1, 1, 1, 0, 2), 48866046108520191927255040),
  ((1, 1, 1, 1, 1), 26786797418455666775818240),
  ((1, 1, 1, 2, 0), 44308386336874600333312000),
  ((1, 1, 2, 0, 1), -7548783887874133820702720),
  ((1, 1, 2, 1, 0), 114678953670624602321059840),
  ((1, 1, 3, 0, 0), 102293268459991791168389120),
  ((1, 2, 0, 0, 2), 49893526432035179950243840),
  ((1, 2, 0, 1, 1), 57394782354861040326410240),
  ((1, 2, 0, 2, 0), 28696234093535996390932480),
  ((1, 2, 1, 0, 1), 8091920085625152083066880),
  ((1, 2, 1, 1, 0), 83312833344222660279664640),
  ((1, 2, 2, 0, 0), 105181964184267781759303680),
  ((1, 3, 0, 0, 1), 11936986843714653352099840),
  ((1, 3, 0, 1, 0), 26518351471915049072721920),
  ((1, 3, 1, 0, 0), 55055084299987083140792320),
  ((1, 4, 0, 0, 0), 11150100658629578116300800),
  ((2, 0, 0, 0, 3), 34707880950553944124293120),
  ((2, 0, 0, 1, 2), 74438728481812450985902080),
  ((2, 0, 0, 2, 1), 48394740264038925703577600),
  ((2, 0, 0, 3, 0), 6624290843972536442552320),
  ((2, 0, 1, 0, 2), 33736229995266970453278720),
  ((2, 0, 1, 1, 1), 14696835600948392173240320),
  ((2, 0, 1, 2, 0), -6297601413312729527091200),
  ((2, 0, 2, 0, 1), -21245264155266262614671360),
  ((2, 0, 2, 1, 0), -6760095595521317619630080),
  ((2, 0, 3, 0, 0), 11618646522823801632194560),
  ((2, 1, 0, 0, 2), 72704167953583494439895040),
  ((2, 1, 0, 1, 1), 92309344814888799111741440),
  ((2, 1, 0, 2, 0), 20803397955674606697185280),
  ((2, 1, 1, 0, 1), 13948518294882280674426880),
  ((2, 1, 1, 1, 0), 4281413096023582719344640),
  ((2, 1, 2, 0, 0), 15717229044739339903303680),
  ((2, 2, 0, 0, 1), 37354799228816864323829760),
  ((2, 2, 0, 1, 0), 20529625650577514828922880),
  ((2, 2, 1, 0, 0), 17399202363538902855188480),
  ((2, 3, 0, 0, 0), 7156663269622422280601600),
  ((3, 0, 0, 0, 2), 33143829839772920850677760),
  ((3, 0, 0, 1, 1), 47454675237134888872181760),
  ((3, 0, 0, 2, 0), 9990583694793146242170880),
  ((3, 0, 1, 0, 1), 15040742888201159819919360),
  ((3, 0, 1, 1, 0), -6473173000593065556049920),
  ((3, 0, 2, 0, 0), -9964961386503746292285440),
  ((3, 1, 0, 0, 1), 45106934203376229144330240),
  ((3, 1, 0, 1, 0), 17945701614955070090117120),
  ((3, 1, 1, 0, 0), -4148896227111250616647680),
  ((3, 2, 0, 0, 0), 5239214742547109353881600),
  ((4, 0, 0, 0, 1), 17319561211995952911482880),
  ((4, 0, 0, 1, 0), 8117901332350746194083840),
  ((4, 0, 1, 0, 0), -652810696458710936453120),
  ((4, 1, 0, 0, 0), 5681511774470096394649600),
  ((5, 0, 0, 0, 0), 2213917728479455013240832)
]


private theorem polynomial39_degree : ∀ t ∈ polynomial39, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial40 : Polynomial := [
  ((0, 0, 0, 0, 5), 122396893374244925957210112),
  ((0, 0, 0, 1, 4), 561854264453276587083694080),
  ((0, 0, 0, 2, 3), 1007473661712464894744330240),
  ((0, 0, 0, 3, 2), 695409662576895316805550080),
  ((0, 0, 0, 4, 1), 297517260799009615102607360),
  ((0, 0, 0, 5, 0), 75902189974345892627480576),
  ((0, 0, 1, 0, 4), 536789163244302565732515840),
  ((0, 0, 1, 1, 3), 1945528444891166192361799680),
  ((0, 0, 1, 2, 2), 1856286602371344993322270720),
  ((0, 0, 1, 3, 1), 967832415002816128147783680),
  ((0, 0, 1, 4, 0), 334064871402426834186403840),
  ((0, 0, 2, 0, 3), 939913166171693834399907840),
  ((0, 0, 2, 1, 2), 1560481525249685485843906560),
  ((0, 0, 2, 2, 1), 1107406182030622837650227200),
  ((0, 0, 2, 3, 0), 610491997915819167438602240),
  ((0, 0, 3, 0, 2), 383740882969858431265013760),
  ((0, 0, 3, 1, 1), 534081077952283892105871360),
  ((0, 0, 3, 2, 0), 607941751591809429348024320),
  ((0, 0, 4, 0, 1), 111874596494924229283676160),
  ((0, 0, 4, 1, 0), 341833570156454295508090880),
  ((0, 0, 5, 0, 0), 83291090237394500812013568),
  ((0, 1, 0, 0, 4), 511724062035328544381337600),
  ((0, 1, 0, 1, 3), 1922925555017727277531136000),
  ((0, 1, 0, 2, 2), 1872682282393518243116482560),
  ((0, 1, 0, 3, 1), 928447260151092328173404160),
  ((0, 1, 0, 4, 0), 273022140757088892931276800),
  ((0, 1, 1, 0, 3), 1884348202786096168682127360),
  ((0, 1, 1, 1, 2), 3192686808051773689236029440),
  ((0, 1, 1, 2, 1), 2132717136392196105133096960),
  ((0, 1, 1, 3, 0), 1015823489956101512379760640),
  ((0, 1, 2, 0, 2), 1182703993154640735004262400),
  ((0, 1, 2, 1, 1), 1528299637912821701804032000),
  ((0, 1, 2, 2, 0), 1581549078803412857535856640),
  ((0, 1, 3, 0, 1), 421150998049368962645360640),
  ((0, 1, 3, 1, 0), 1262639346626223832322539520),
  ((0, 1, 4, 0, 0), 410362120616997063491584000),
  ((0, 2, 0, 0, 3), 946293419607394871064657920),
  ((0, 2, 0, 1, 2), 1613831339381705868291604480),
  ((0, 2, 0, 2, 1), 1097551983924123921872322560),
  ((0, 2, 0, 3, 0), 535198010746909941248819200),
  ((0, 2, 1, 0, 2), 1171964660694159814568181760),
  ((0, 2, 1, 1, 1), 1578244426533300241967349760),
  ((0, 2, 1, 2, 0), 1743097991934226485403975680),
  ((0, 2, 2, 0, 1), 653010705625211107268362240),
  ((0, 2, 2, 1, 0), 2169635385724681905000939520),
  ((0, 2, 3, 0, 0), 968193770708213324610273280),
  ((0, 3, 0, 0, 2), 357137848024000132766760960),
  ((0, 3, 0, 1, 1), 507418681713309778507202560),
  ((0, 3, 0, 2, 0), 682288138476090188491653120),
  ((0, 3, 1, 0, 1), 418345753418935839804620800),
  ((0, 3, 1, 1, 0), 1752867138002753126452428800),
  ((0, 3, 2, 0, 0), 1197598137075014460862627840),
  ((0, 4, 0, 0, 1), 89495995717626127680798720),
  ((0, 4, 0, 1, 0), 534901907255644455813775360),
  ((0, 4, 1, 0, 0), 746915574502009755223982080),
  ((0, 5, 0, 0, 0), 187510132940617465064325120),
  ((1, 0, 0, 0, 4), 461593859617380501678981120),
  ((1, 0, 0, 1, 3), 1877719775270849447869808640),
  ((1, 0, 0, 2, 2), 1905473642437864742704906240),
  ((1, 0, 0, 3, 1), 849676950447644728224645120),
  ((1, 0, 0, 4, 0), 150936679466413010421022720),
  ((1, 0, 1, 0, 3), 1916799938001675509594849280),
  ((1, 0, 1, 1, 2), 3464759657205670092493291520),
  ((1, 0, 1, 2, 1), 1974750334947899565775257600),
  ((1, 0, 1, 3, 0), 446863837931405217292615680),
  ((1, 0, 2, 0, 2), 1402128615883581091762667520),
  ((1, 0, 2, 1, 1), 1360320282767918291138641920),
  ((1, 0, 2, 2, 0), 516066907468300808429240320),
  ((1, 0, 3, 0, 1), 323531361816721991726530560),
  ((1, 0, 3, 1, 0), 333862189632534671660154880),
  ((1, 0, 4, 0, 0), 99246608536092819608043520),
  ((1, 1, 0, 0, 3), 2002696089392826253616087040),
  ((1, 1, 0, 1, 2), 3812115756383051703920885760),
  ((1, 1, 0, 2, 1), 2344772246335561724875243520),
  ((1, 1, 0, 3, 0), 544986523474766022364364800),
  ((1, 1, 1, 0, 2), 3108390112250994892912721920),
  ((1, 1, 1, 1, 1), 3382487792771732239988817920),
  ((1, 1, 1, 2, 0), 1374642915971581019642920960),
  ((1, 1, 2, 0, 1), 1245352442496152919689134080),
  ((1, 1, 2, 1, 0), 1416631077660295824240803840),
  ((1, 1, 3, 0, 0), 576028339864068418814607360),
  ((1, 2, 0, 0, 2), 1596592845825125758407802880),
  ((1, 2, 0, 1, 1), 1836633035355553290445127680),
  ((1, 2, 0, 2, 0), 918279490993151884509839360),
  ((1, 2, 1, 0, 1), 1324824296692142091691622400),
  ((1, 2, 1, 1, 0), 1989953354326043039000166400),
  ((1, 2, 2, 0, 0), 1245584105111895324250603520),
  ((1, 3, 0, 0, 1), 381983578998868907267194880),
  ((1, 3, 0, 1, 0), 848587247101281570327101440),
  ((1, 3, 1, 0, 0), 1109894573427710843231928320),
  ((1, 4, 0, 0, 0), 356803221076146499721625600),
  ((2, 0, 0, 0, 3), 1110652190417726211977379840),
  ((2, 0, 0, 1, 2), 2382039311417998431548866560),
  ((2, 0, 0, 2, 1), 1548631688449245622514483200),
  ((2, 0, 0, 3, 0), 211977307007121166161674240),
  ((2, 0, 1, 0, 2), 2130683512233371728084992000),
  ((2, 0, 1, 1, 1), 2512973780997648940636569600),
  ((2, 0, 1, 2, 0), 378786394737067347190743040),
  ((2, 0, 2, 0, 1), 1022354654250503474511872000),
  ((2, 0, 2, 1, 0), 180222347174431703013785600),
  ((2, 0, 3, 0, 0), -215698122580610923888640),
  ((2, 1, 0, 0, 2), 2326533374514671822076641280),
  ((2, 1, 0, 1, 1), 2953899034076441571575726080),
  ((2, 1, 0, 2, 0), 665708734581587414309928960),
  ((2, 1, 1, 0, 1), 2388309134480175489718681600),
  ((2, 1, 1, 1, 0), 929896287054220687835136000),
  ((2, 1, 2, 0, 0), 298876888081809331370065920),
  ((2, 2, 0, 0, 1), 1195353575322139658362552320),
  ((2, 2, 0, 1, 0), 656948020818480474525532160),
  ((2, 2, 1, 0, 0), 529869545458883694669332480),
  ((2, 3, 0, 0, 0), 229013224627917512979251200),
  ((3, 0, 0, 0, 2), 1060602554872733467221688320),
  ((3, 0, 0, 1, 1), 1518549607588316443909816320),
  ((3, 0, 0, 2, 0), 319698678233380679749468160),
  ((3, 0, 1, 0, 1), 1349103803778959543453614080),
  ((3, 0, 1, 1, 0), 415974917260958707524567040),
  ((3, 0, 2, 0, 0), 76503784899647680754483200),
  ((3, 1, 0, 0, 1), 1443421894508039332618567680),
  ((3, 1, 0, 1, 0), 574262451678562242883747840),
  ((3, 1, 1, 0, 0), 297234413932306159391211520),
  ((3, 2, 0, 0, 0), 167654871761507499324211200),
  ((4, 0, 0, 0, 1), 554225958783870493167452160),
  ((4, 0, 0, 1, 0), 259772842635223878210682880),
  ((4, 0, 1, 0, 0), 166668447135017026076016640),
  ((4, 1, 0, 0, 0), 181808376783043084628787200),
  ((5, 0, 0, 0, 0), 70845367311342560423706624)
]


private theorem polynomial40_degree : ∀ t ∈ polynomial40, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial41 : Polynomial := [
  ((0, 0, 0, 0, 5), 3916700587975837630630723584),
  ((0, 0, 0, 1, 4), 17979336462504850786678210560),
  ((0, 0, 0, 2, 3), 32239157174798876631818567680),
  ((0, 0, 0, 3, 2), 22253109202460650137777602560),
  ((0, 0, 0, 4, 1), 9520552345568307683283435520),
  ((0, 0, 0, 5, 0), 2428870079179068564079378432),
  ((0, 0, 1, 0, 4), 15974128365786929078583951360),
  ((0, 0, 1, 1, 3), 61171971522592250243705733120),
  ((0, 0, 1, 2, 2), 60188163916947355776434831360),
  ((0, 0, 1, 3, 1), 29080149847207373701958860800),
  ((0, 0, 1, 4, 0), 7760024813901437513718824960),
  ((0, 0, 2, 0, 3), 31738922356728764447777095680),
  ((0, 0, 2, 1, 2), 59258243950986832079088517120),
  ((0, 0, 2, 2, 1), 37046305643422144207519744000),
  ((0, 0, 2, 3, 0), 10154665142834764407143137280),
  ((0, 0, 3, 0, 2), 19908622263838178873337446400),
  ((0, 0, 3, 1, 1), 23703698997224670271163596800),
  ((0, 0, 3, 2, 0), 7289974928122233058869903360),
  ((0, 0, 4, 0, 1), 6722180750249959464286289920),
  ((0, 0, 4, 1, 0), 3063331733719206511834562560),
  ((0, 0, 5, 0, 0), 496339599996913976750374912),
  ((0, 1, 0, 0, 4), 16375169985130513420202803200),
  ((0, 1, 0, 1, 3), 61533617760567272880996352000),
  ((0, 1, 0, 2, 2), 59925833036592583779727441920),
  ((0, 1, 0, 3, 1), 29710312324834954501548933120),
  ((0, 1, 0, 4, 0), 8736708504226844573800857600),
  ((0, 1, 1, 0, 3), 62192708674862758756771430400),
  ((0, 1, 1, 1, 2), 112076841030957206290510643200),
  ((0, 1, 1, 2, 1), 71639830123644125280133447680),
  ((0, 1, 1, 3, 0), 24972960214893880555906007040),
  ((0, 1, 2, 0, 2), 52941019839362459599949004800),
  ((0, 1, 2, 1, 1), 62917491718087964106948608000),
  ((0, 1, 2, 2, 0), 28975205834852650331909652480),
  ((0, 1, 3, 0, 1), 21992937878134946818686976000),
  ((0, 1, 3, 1, 0), 16733716652077210349128908800),
  ((0, 1, 4, 0, 0), 3528620278556448115392512000),
  ((0, 2, 0, 0, 3), 30281389427436635874069053440),
  ((0, 2, 0, 1, 2), 51642602860214587785331343360),
  ((0, 2, 0, 2, 1), 35121663485571965499914321920),
  ((0, 2, 0, 3, 0), 17126336343901118119962214400),
  ((0, 2, 1, 0, 2), 44296920104308569167615754240),
  ((0, 2, 1, 1, 1), 54638039390221656518599639040),
  ((0, 2, 1, 2, 0), 42582039726838053918621040640),
  ((0, 2, 2, 0, 1), 25385508621115942858580295680),
  ((0, 2, 2, 1, 0), 38532294086953643348213104640),
  ((0, 2, 3, 0, 0), 11645209172161999371417681920),
  ((0, 3, 0, 0, 2), 11428411136768004248536350720),
  ((0, 3, 0, 1, 1), 16237397814825912912230481920),
  ((0, 3, 0, 2, 0), 21833220431234886031732899840),
  ((0, 3, 1, 0, 1), 12805269318684875953149050880),
  ((0, 3, 1, 1, 0), 41623270161664555148472483840),
  ((0, 3, 2, 0, 0), 20292047481045142536590458880),
  ((0, 4, 0, 0, 1), 2863871862964036085785559040),
  ((0, 4, 0, 1, 0), 17116861032180622586040811520),
  ((0, 4, 1, 0, 0), 17659500729250500079129722880),
  ((0, 5, 0, 0, 0), 6000324254099758882058403840),
  ((1, 0, 0, 0, 4), 14771003507756176053727395840),
  ((1, 0, 0, 1, 3), 60087032808667182331833876480),
  ((1, 0, 0, 2, 2), 60975156558011671766556999680),
  ((1, 0, 0, 3, 1), 27189662414324631303188643840),
  ((1, 0, 0, 4, 0), 4829973742925216333472727040),
  ((1, 0, 1, 0, 3), 66209669101394046936793743360),
  ((1, 0, 1, 1, 2), 131661412480666671289456394240),
  ((1, 0, 1, 2, 1), 81152219389542252972867584000),
  ((1, 0, 1, 3, 0), 13933095231130360793855426560),
  ((1, 0, 2, 0, 2), 70762426439748199596781731840),
  ((1, 0, 2, 1, 1), 87535333340225324033129840640),
  ((1, 0, 2, 2, 0), 17861885853140620336473047040),
  ((1, 0, 3, 0, 1), 34529823667160358175123701760),
  ((1, 0, 3, 1, 0), 11925292025220678852416634880),
  ((1, 0, 4, 0, 0), 2698454384173311092892631040),
  ((1, 1, 0, 0, 3), 64086274860570440115714785280),
  ((1, 1, 0, 1, 2), 121987704204257654525468344320),
  ((1, 1, 0, 2, 1), 75032711882737975196007792640),
  ((1, 1, 0, 3, 0), 17439568751192512715659673600),
  ((1, 1, 1, 0, 2), 124183309780485416593056071680),
  ((1, 1, 1, 1, 1), 148644573774793846130244321280),
  ((1, 1, 1, 2, 0), 43296966162156093572204462080),
  ((1, 1, 2, 0, 1), 82817891159844975175857602560),
  ((1, 1, 2, 1, 0), 39993688054435391428498554880),
  ((1, 1, 3, 0, 0), 11170875459827111592974090240),
  ((1, 2, 0, 0, 2), 51090971066404024269049692160),
  ((1, 2, 0, 1, 1), 58772257131377705294244085760),
  ((1, 2, 0, 2, 0), 29384943711780860304314859520),
  ((1, 2, 1, 0, 1), 59448503157382742534667632640),
  ((1, 2, 1, 1, 0), 52861590335408063808819691520),
  ((1, 2, 2, 0, 0), 22466302490513481692495216640),
  ((1, 3, 0, 0, 1), 12223474527963805032550236160),
  ((1, 3, 0, 1, 0), 27154791907241010250467246080),
  ((1, 3, 1, 0, 0), 25086736362936733907046891520),
  ((1, 4, 0, 0, 0), 11417703074436687991092019200),
  ((2, 0, 0, 0, 3), 35540870093367238783276154880),
  ((2, 0, 0, 1, 2), 76225257965375949809563729920),
  ((2, 0, 0, 2, 1), 49556214030375859920463462400),
  ((2, 0, 0, 3, 0), 6783273824227877317173575680),
  ((2, 0, 1, 0, 2), 84999858829625154076000911360),
  ((2, 0, 1, 1, 1), 113097961660201572357856296960),
  ((2, 0, 1, 2, 0), 21406118870995350183026360320),
  ((2, 0, 2, 0, 1), 67160174546324840511019417600),
  ((2, 0, 2, 1, 0), 23894273238149208758812672000),
  ((2, 0, 3, 0, 0), 7751040049999560768130908160),
  ((2, 1, 0, 0, 2), 74449067984469498306452520960),
  ((2, 1, 0, 1, 1), 94524769090446130290423234560),
  ((2, 1, 0, 2, 0), 21302679506610797257917726720),
  ((2, 1, 1, 0, 1), 107497197088068695801190154240),
  ((2, 1, 1, 1, 0), 42442938273438518663782072320),
  ((2, 1, 2, 0, 0), 18251443124615890538531389440),
  ((2, 2, 0, 0, 1), 38251314410308469067601674240),
  ((2, 2, 0, 1, 0), 21022336666191375184817029120),
  ((2, 2, 1, 0, 0), 16525346571894499082271457280),
  ((2, 3, 0, 0, 0), 7328423188093360415336038400),
  ((3, 0, 0, 0, 2), 33939281755927470951094026240),
  ((3, 0, 0, 1, 1), 48593587442826126205114122240),
  ((3, 0, 0, 2, 0), 10230357703468181751982981120),
  ((3, 0, 1, 0, 1), 57056122222631064257974763520),
  ((3, 0, 1, 1, 0), 23281060604829667525876776960),
  ((3, 0, 2, 0, 0), 11613049972425131114364928000),
  ((3, 1, 0, 0, 1), 46189500624257258643794165760),
  ((3, 1, 0, 1, 0), 18376398453713991772279930880),
  ((3, 1, 1, 0, 0), 16391486737031655966501765120),
  ((3, 2, 0, 0, 0), 5364955896368239978374758400),
  ((4, 0, 0, 0, 1), 17735230681083855781358469120),
  ((4, 0, 0, 1, 0), 8312730964327164102741852160),
  ((4, 0, 1, 0, 0), 8334324539067677251112796160),
  ((4, 1, 0, 0, 0), 5817868057057378708121190400),
  ((5, 0, 0, 0, 0), 2267051753962961933558611968)
]


private theorem polynomial41_degree : ∀ t ∈ polynomial41, degree t.1 = 5 := by decide +kernel

private theorem polynomial41_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial41 x :=
  eval_nonnegative polynomial41 (by decide +kernel) x hx


private noncomputable def polynomial42 : Polynomial := [
  ((0, 0, 0, 0, 5), 3916700587975837630630723584),
  ((0, 0, 0, 1, 4), 17979336462504850786678210560),
  ((0, 0, 0, 2, 3), 32239157174798876631818567680),
  ((0, 0, 0, 3, 2), 22253109202460650137777602560),
  ((0, 0, 0, 4, 1), 9520552345568307683283435520),
  ((0, 0, 0, 5, 0), 2428870079179068564079378432),
  ((0, 0, 1, 0, 4), 17177253223817682103440506880),
  ((0, 0, 1, 1, 3), 62256910236517318155577589760),
  ((0, 0, 1, 2, 2), 59401171275883039786312663040),
  ((0, 0, 1, 3, 1), 30970637280090116100729077760),
  ((0, 0, 1, 4, 0), 10690075884877658693964922880),
  ((0, 0, 2, 0, 3), 30077221317494202700797050880),
  ((0, 0, 2, 1, 2), 49935408807989935547005009920),
  ((0, 0, 2, 2, 1), 35436997824979930804807270400),
  ((0, 0, 2, 3, 0), 19535743933306213358035271680),
  ((0, 0, 3, 0, 2), 12279708255035469800480440320),
  ((0, 0, 3, 1, 1), 17090594494473084547387883520),
  ((0, 0, 3, 2, 0), 19454136050937901739136778240),
  ((0, 0, 4, 0, 1), 3579987087837575337077637120),
  ((0, 0, 4, 1, 0), 10938674245006537456258908160),
  ((0, 0, 5, 0, 0), 2665314887596624025984434176),
  ((0, 1, 0, 0, 4), 16375169985130513420202803200),
  ((0, 1, 0, 1, 3), 61533617760567272880996352000),
  ((0, 1, 0, 2, 2), 59925833036592583779727441920),
  ((0, 1, 0, 3, 1), 29710312324834954501548933120),
  ((0, 1, 0, 4, 0), 8736708504226844573800857600),
  ((0, 1, 1, 0, 3), 60299142489155077397828075520),
  ((0, 1, 1, 1, 2), 102165977857656758055552942080),
  ((0, 1, 1, 2, 1), 68246948364550275364259102720),
  ((0, 1, 1, 3, 0), 32506351678595248396152340480),
  ((0, 1, 2, 0, 2), 37846527780948503520136396800),
  ((0, 1, 2, 1, 1), 48905588413210294457729024000),
  ((0, 1, 2, 2, 0), 50609570521709211441147412480),
  ((0, 1, 3, 0, 1), 13476831937579806804651540480),
  ((0, 1, 3, 1, 0), 40404459092039162634321264640),
  ((0, 1, 4, 0, 0), 13131587859743906031730688000),
  ((0, 2, 0, 0, 3), 30281389427436635874069053440),
  ((0, 2, 0, 1, 2), 51642602860214587785331343360),
  ((0, 2, 0, 2, 1), 35121663485571965499914321920),
  ((0, 2, 0, 3, 0), 17126336343901118119962214400),
  ((0, 2, 1, 0, 2), 37502869142213114066181816320),
  ((0, 2, 1, 1, 1), 50503821649065607742955192320),
  ((0, 2, 1, 2, 0), 55779135741895247532927221760),
  ((0, 2, 2, 0, 1), 20896342580006755432587591680),
  ((0, 2, 2, 1, 0), 69428332343189820960030064640),
  ((0, 2, 3, 0, 0), 30982200662662826387528744960),
  ((0, 3, 0, 0, 2), 11428411136768004248536350720),
  ((0, 3, 0, 1, 1), 16237397814825912912230481920),
  ((0, 3, 0, 2, 0), 21833220431234886031732899840),
  ((0, 3, 1, 0, 1), 13387064109405946873747865600),
  ((0, 3, 1, 1, 0), 56091748416088100046477721600),
  ((0, 3, 2, 0, 0), 38323140386400462747604090880),
  ((0, 4, 0, 0, 1), 2863871862964036085785559040),
  ((0, 4, 0, 1, 0), 17116861032180622586040811520),
  ((0, 4, 1, 0, 0), 23901298384064312167167426560),
  ((0, 5, 0, 0, 0), 6000324254099758882058403840),
  ((1, 0, 0, 0, 4), 15974128365786929078583951360),
  ((1, 0, 0, 1, 3), 61171971522592250243705733120),
  ((1, 0, 0, 2, 2), 60188163916947355776434831360),
  ((1, 0, 0, 3, 1), 29080149847207373701958860800),
  ((1, 0, 0, 4, 0), 7760024813901437513718824960),
  ((1, 0, 1, 0, 3), 60746020325521010854314639360),
  ((1, 0, 1, 1, 2), 105371563323280657026897674240),
  ((1, 0, 1, 2, 1), 67033003184146323857211392000),
  ((1, 0, 1, 3, 0), 26685565340208696834717122560),
  ((1, 0, 2, 0, 2), 40853620236690502168923340800),
  ((1, 0, 2, 1, 1), 47401016265996319479300096000),
  ((1, 0, 2, 2, 0), 37438274595899665543573012480),
  ((1, 0, 3, 0, 1), 12336475964742702541779763200),
  ((1, 0, 3, 1, 0), 27219143524133629659080294400),
  ((1, 0, 4, 0, 0), 8251232955569045178689781760),
  ((1, 1, 0, 0, 3), 62192708674862758756771430400),
  ((1, 1, 0, 1, 2), 112076841030957206290510643200),
  ((1, 1, 0, 2, 1), 71639830123644125280133447680),
  ((1, 1, 0, 3, 0), 24972960214893880555906007040),
  ((1, 1, 1, 0, 2), 87580769576964421806739947520),
  ((1, 1, 1, 1, 1), 103025393097558010297550110720),
  ((1, 1, 1, 2, 0), 72603857177254507755434147840),
  ((1, 1, 2, 0, 1), 40140886986308156922003456000),
  ((1, 1, 2, 1, 0), 83272785880623477139334758400),
  ((1, 1, 3, 0, 0), 35479629157312906764495093760),
  ((1, 2, 0, 0, 2), 44296920104308569167615754240),
  ((1, 2, 0, 1, 1), 54638039390221656518599639040),
  ((1, 2, 0, 2, 0), 42582039726838053918621040640),
  ((1, 2, 1, 0, 1), 42093531327081028899653550080),
  ((1, 2, 1, 1, 0), 101267586012406509584032727040),
  ((1, 2, 2, 0, 0), 66402646675784564769302773760),
  ((1, 3, 0, 0, 1), 12805269318684875953149050880),
  ((1, 3, 0, 1, 0), 41623270161664555148472483840),
  ((1, 3, 1, 0, 0), 56081453561243836239314944000),
  ((1, 4, 0, 0, 0), 17659500729250500079129722880),
  ((2, 0, 0, 0, 3), 31738922356728764447777095680),
  ((2, 0, 0, 1, 2), 59258243950986832079088517120),
  ((2, 0, 0, 2, 1), 37046305643422144207519744000),
  ((2, 0, 0, 3, 0), 10154665142834764407143137280),
  ((2, 0, 1, 0, 2), 48689307143280873643242946560),
  ((2, 0, 1, 1, 1), 54686860643122697593851740160),
  ((2, 0, 1, 2, 0), 25877963715592778016746373120),
  ((2, 0, 2, 0, 1), 21313570549361718603148165120),
  ((2, 0, 2, 1, 0), 25862482696086091928342364160),
  ((2, 0, 3, 0, 0), 9837453107165885405027368960),
  ((2, 1, 0, 0, 2), 52941019839362459599949004800),
  ((2, 1, 0, 1, 1), 62917491718087964106948608000),
  ((2, 1, 0, 2, 0), 28975205834852650331909652480),
  ((2, 1, 1, 0, 1), 49139736108964705736264253440),
  ((2, 1, 1, 1, 0), 60408611858027870666274897920),
  ((2, 1, 2, 0, 0), 35913077051007975750107136000),
  ((2, 2, 0, 0, 1), 25385508621115942858580295680),
  ((2, 2, 0, 1, 0), 38532294086953643348213104640),
  ((2, 2, 1, 0, 0), 47404952542458514536010874880),
  ((2, 3, 0, 0, 0), 20292047481045142536590458880),
  ((3, 0, 0, 0, 2), 19908622263838178873337446400),
  ((3, 0, 0, 1, 1), 23703698997224670271163596800),
  ((3, 0, 0, 2, 0), 7289974928122233058869903360),
  ((3, 0, 1, 0, 1), 19247622334839317539166617600),
  ((3, 0, 1, 1, 0), 12581361844532973242259865600),
  ((3, 0, 2, 0, 0), 6016988976489631095004856320),
  ((3, 1, 0, 0, 1), 21992937878134946818686976000),
  ((3, 1, 0, 1, 0), 16733716652077210349128908800),
  ((3, 1, 1, 0, 0), 17058086768624473330166005760),
  ((3, 2, 0, 0, 0), 11645209172161999371417681920),
  ((4, 0, 0, 0, 1), 6722180750249959464286289920),
  ((4, 0, 0, 1, 0), 3063331733719206511834562560),
  ((4, 0, 1, 0, 0), 2264941615795828674611118080),
  ((4, 1, 0, 0, 0), 3528620278556448115392512000),
  ((5, 0, 0, 0, 0), 496339599996913976750374912)
]


private theorem polynomial42_degree : ∀ t ∈ polynomial42, degree t.1 = 5 := by decide +kernel

private theorem polynomial42_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial42 x :=
  eval_nonnegative polynomial42 (by decide +kernel) x hx


private theorem polynomial40_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial40) x = eval polynomial41 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial40) polynomial41
    (splitRaw_homogeneous polynomial40 0 2 (by decide) polynomial40_degree)
    polynomial41_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial40_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial40) x = eval polynomial42 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial40) polynomial42
    (splitRaw_homogeneous polynomial40 2 0 (by decide) polynomial40_degree)
    polynomial42_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial40_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial40 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial40
    (summed_exponents_le_five polynomial40_degree (by decide))
    (summed_exponents_le_five polynomial40_degree (by decide))
    (fun z hz => (polynomial40_split_0_2 z).symm ▸ polynomial41_nonnegative z hz)
    (fun z hz => (polynomial40_split_2_0 z).symm ▸ polynomial42_nonnegative z hz) x hx


private noncomputable def polynomial43 : Polynomial := [
  ((0, 0, 0, 0, 5), 122396893374244925957210112),
  ((0, 0, 0, 1, 4), 561854264453276587083694080),
  ((0, 0, 0, 2, 3), 1007473661712464894744330240),
  ((0, 0, 0, 3, 2), 695409662576895316805550080),
  ((0, 0, 0, 4, 1), 297517260799009615102607360),
  ((0, 0, 0, 5, 0), 75902189974345892627480576),
  ((0, 0, 1, 0, 4), 611984466871224629786050560),
  ((0, 0, 1, 1, 3), 2013337114511482936853790720),
  ((0, 0, 1, 2, 2), 1807099562304825243939635200),
  ((0, 0, 1, 3, 1), 1085987879557987528070922240),
  ((0, 0, 1, 4, 0), 517193063338440657951784960),
  ((0, 0, 2, 0, 3), 1036704979101150530387312640),
  ((0, 0, 2, 1, 2), 1694446098005400189937909760),
  ((0, 0, 2, 2, 1), 2028755746675937841564876800),
  ((0, 0, 2, 3, 0), 1760217622807587401330851840),
  ((0, 0, 3, 0, 2), 662177069818553072017735680),
  ((0, 0, 3, 1, 1), 2338765446953579409655726080),
  ((0, 0, 3, 2, 0), 3237140494102026215699251200),
  ((0, 0, 4, 0, 1), 1147179617612977039034286080),
  ((0, 0, 4, 1, 0), 2947152002254024630064906240),
  ((0, 0, 5, 0, 0), 1032119953398594793575022592),
  ((0, 1, 0, 0, 4), 511724062035328544381337600),
  ((0, 1, 0, 1, 3), 1922925555017727277531136000),
  ((0, 1, 0, 2, 2), 1872682282393518243116482560),
  ((0, 1, 0, 3, 1), 928447260151092328173404160),
  ((0, 1, 0, 4, 0), 273022140757088892931276800),
  ((0, 1, 1, 0, 3), 1766000316179366083748167680),
  ((0, 1, 1, 1, 2), 2573257859720495674551173120),
  ((0, 1, 1, 2, 1), 1920662026448830485390950400),
  ((0, 1, 1, 3, 0), 1486660456437437002395156480),
  ((0, 1, 2, 0, 2), 840569122631244976268247040),
  ((0, 1, 2, 1, 1), 2302122000184263898814218240),
  ((0, 1, 2, 2, 0), 4242619217852076805167513600),
  ((0, 1, 3, 0, 1), 1720994588862651669225144320),
  ((0, 1, 3, 1, 0), 5720120584798486494403624960),
  ((0, 1, 4, 0, 0), 2740414312205073756675112960),
  ((0, 2, 0, 0, 3), 946293419607394871064657920),
  ((0, 2, 0, 1, 2), 1613831339381705868291604480),
  ((0, 2, 0, 2, 1), 1097551983924123921872322560),
  ((0, 2, 0, 3, 0), 535198010746909941248819200),
  ((0, 2, 1, 0, 2), 747336475563193870728560640),
  ((0, 2, 1, 1, 1), 1319855817711047193489571840),
  ((0, 2, 1, 2, 0), 2567916492875301086298112000),
  ((0, 2, 2, 0, 1), 1157747804438699904052756480),
  ((0, 2, 2, 1, 0), 5355582855065122016528957440),
  ((0, 2, 3, 0, 0), 3655297964374385189894225920),
  ((0, 3, 0, 0, 2), 357137848024000132766760960),
  ((0, 3, 0, 1, 1), 507418681713309778507202560),
  ((0, 3, 0, 2, 0), 682288138476090188491653120),
  ((0, 3, 1, 0, 1), 454707927839002772342046720),
  ((0, 3, 1, 1, 0), 2657147028904224682577756160),
  ((0, 3, 2, 0, 0), 2799616626072553669965905920),
  ((0, 4, 0, 0, 1), 89495995717626127680798720),
  ((0, 4, 0, 1, 0), 534901907255644455813775360),
  ((0, 4, 1, 0, 0), 1137027927927873010726338560),
  ((0, 5, 0, 0, 0), 187510132940617465064325120),
  ((1, 0, 0, 0, 4), 536789163244302565732515840),
  ((1, 0, 0, 1, 3), 1945528444891166192361799680),
  ((1, 0, 0, 2, 2), 1856286602371344993322270720),
  ((1, 0, 0, 3, 1), 967832415002816128147783680),
  ((1, 0, 0, 4, 0), 334064871402426834186403840),
  ((1, 0, 1, 0, 3), 1842852726685099828004782080),
  ((1, 0, 1, 1, 2), 2777166443793071850882334720),
  ((1, 0, 1, 2, 1), 2454874393174591784825651200),
  ((1, 0, 1, 3, 0), 1995104153731871452461793280),
  ((1, 0, 2, 0, 2), 1127059644337348536214487040),
  ((1, 0, 2, 1, 1), 3480665585353382481352458240),
  ((1, 0, 2, 2, 0), 5609819783965577265650073600),
  ((1, 0, 3, 0, 1), 2437925559259965790953144320),
  ((1, 0, 3, 1, 0), 7237242440852889500867624960),
  ((1, 0, 4, 0, 0), 3345460675902048809475112960),
  ((1, 1, 0, 0, 3), 1884348202786096168682127360),
  ((1, 1, 0, 1, 2), 3192686808051773689236029440),
  ((1, 1, 0, 2, 1), 2132717136392196105133096960),
  ((1, 1, 0, 3, 0), 1015823489956101512379760640),
  ((1, 1, 1, 0, 2), 1622425860367568047104327680),
  ((1, 1, 1, 1, 1), 2730710758879554567227310080),
  ((1, 1, 1, 2, 0), 4951553399242070410500505600),
  ((1, 1, 2, 0, 1), 2460711341087991362706472960),
  ((1, 1, 2, 1, 0), 10415044135927723378742394880),
  ((1, 1, 3, 0, 0), 7117520919770016172044451840),
  ((1, 2, 0, 0, 2), 1171964660694159814568181760),
  ((1, 2, 0, 1, 1), 1578244426533300241967349760),
  ((1, 2, 0, 2, 0), 1743097991934226485403975680),
  ((1, 2, 1, 0, 1), 1287218525808702337381826560),
  ((1, 2, 1, 1, 0), 6688588188572684581003591680),
  ((1, 2, 2, 0, 0), 7165858373509862292990197760),
  ((1, 3, 0, 0, 1), 418345753418935839804620800),
  ((1, 3, 0, 1, 0), 1752867138002753126452428800),
  ((1, 3, 1, 0, 0), 3680497974872347000218583040),
  ((1, 4, 0, 0, 0), 746915574502009755223982080),
  ((2, 0, 0, 0, 3), 939913166171693834399907840),
  ((2, 0, 0, 1, 2), 1560481525249685485843906560),
  ((2, 0, 0, 2, 1), 1107406182030622837650227200),
  ((2, 0, 0, 3, 0), 610491997915819167438602240),
  ((2, 0, 1, 0, 2), 900316681935569495827415040),
  ((2, 0, 1, 1, 1), 1844166184945785061496586240),
  ((2, 0, 1, 2, 0), 3131583602082555767658905600),
  ((2, 0, 2, 0, 1), 1766156799228353026960916480),
  ((2, 0, 2, 1, 0), 6381054893134126765247037440),
  ((2, 0, 3, 0, 0), 4203570640490201048070225920),
  ((2, 1, 0, 0, 2), 1182703993154640735004262400),
  ((2, 1, 0, 1, 1), 1528299637912821701804032000),
  ((2, 1, 0, 2, 0), 1581549078803412857535856640),
  ((2, 1, 1, 0, 1), 1281553545800060856183029760),
  ((2, 1, 1, 1, 0), 6159205002097047169694433280),
  ((2, 1, 2, 0, 0), 6691397743705328342280437760),
  ((2, 2, 0, 0, 1), 653010705625211107268362240),
  ((2, 2, 0, 1, 0), 2169635385724681905000939520),
  ((2, 2, 1, 0, 0), 4563578519137384623411036160),
  ((2, 3, 0, 0, 0), 1197598137075014460862627840),
  ((3, 0, 0, 0, 2), 383740882969858431265013760),
  ((3, 0, 0, 1, 1), 534081077952283892105871360),
  ((3, 0, 0, 2, 0), 607941751591809429348024320),
  ((3, 0, 1, 0, 1), 571465410142671842542878720),
  ((3, 0, 1, 1, 0), 2400806371619099692404572160),
  ((3, 0, 2, 0, 0), 2537455043084456864692305920),
  ((3, 1, 0, 0, 1), 421150998049368962645360640),
  ((3, 1, 0, 1, 0), 1262639346626223832322539520),
  ((3, 1, 1, 0, 0), 2706868625071908089118064640),
  ((3, 2, 0, 0, 0), 968193770708213324610273280),
  ((4, 0, 0, 0, 1), 111874596494924229283676160),
  ((4, 0, 0, 1, 0), 341833570156454295508090880),
  ((4, 0, 1, 0, 0), 733664293837852188512092160),
  ((4, 1, 0, 0, 0), 410362120616997063491584000),
  ((5, 0, 0, 0, 0), 83291090237394500812013568)
]


private theorem polynomial43_degree : ∀ t ∈ polynomial43, degree t.1 = 5 := by decide +kernel

private theorem polynomial43_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial43 x :=
  eval_nonnegative polynomial43 (by decide +kernel) x hx


private theorem polynomial39_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial39) x = eval polynomial40 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial39) polynomial40
    (splitRaw_homogeneous polynomial39 0 2 (by decide) polynomial39_degree)
    polynomial40_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial39_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial39) x = eval polynomial43 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial39) polynomial43
    (splitRaw_homogeneous polynomial39 2 0 (by decide) polynomial39_degree)
    polynomial43_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial39_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial39 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial39
    (summed_exponents_le_five polynomial39_degree (by decide))
    (summed_exponents_le_five polynomial39_degree (by decide))
    (fun z hz => (polynomial39_split_0_2 z).symm ▸ polynomial40_nonnegative z hz)
    (fun z hz => (polynomial39_split_2_0 z).symm ▸ polynomial43_nonnegative z hz) x hx


private theorem polynomial37_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial37) x = eval polynomial38 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial37) polynomial38
    (splitRaw_homogeneous polynomial37 1 2 (by decide) polynomial37_degree)
    polynomial38_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial37_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial37) x = eval polynomial39 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial37) polynomial39
    (splitRaw_homogeneous polynomial37 2 1 (by decide) polynomial37_degree)
    polynomial39_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial37_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial37 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial37
    (summed_exponents_le_five polynomial37_degree (by decide))
    (summed_exponents_le_five polynomial37_degree (by decide))
    (fun z hz => (polynomial37_split_1_2 z).symm ▸ polynomial38_nonnegative z hz)
    (fun z hz => (polynomial37_split_2_1 z).symm ▸ polynomial39_nonnegative z hz) x hx


private noncomputable def polynomial44 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 499730529331375531622400),
  ((0, 0, 0, 2, 3), 1015552145437543198883840),
  ((0, 0, 0, 3, 2), 1036713064050887564984320),
  ((0, 0, 0, 4, 1), 641645358134592971735040),
  ((0, 0, 0, 5, 0), 145648557544987159429120),
  ((0, 0, 1, 0, 4), 548685805130152917073920),
  ((0, 0, 1, 1, 3), 1969294465174195939573760),
  ((0, 0, 1, 2, 2), 2745081835653167007662080),
  ((0, 0, 1, 3, 1), 2211870440061161428746240),
  ((0, 0, 1, 4, 0), 628123701811073182597120),
  ((0, 0, 2, 0, 3), 983860997766078998773760),
  ((0, 0, 2, 1, 2), 2309920325348190094622720),
  ((0, 0, 2, 2, 1), 2591057352054925230080000),
  ((0, 0, 2, 3, 0), 960651289617767394181120),
  ((0, 0, 3, 0, 2), 679110998610249332817920),
  ((0, 0, 3, 1, 1), 1263818561361415422607360),
  ((0, 0, 3, 2, 0), 643321010814353362124800),
  ((0, 0, 4, 0, 1), 290544199999032827248640),
  ((0, 0, 4, 1, 0), 236160973051775652659200),
  ((0, 0, 5, 0, 0), 74123232396822160769024),
  ((0, 1, 0, 0, 4), 401819977733820760719360),
  ((0, 1, 0, 1, 3), 2154723942276867314155520),
  ((0, 1, 0, 2, 2), 3840253905151654069534720),
  ((0, 1, 0, 3, 1), 3276003417492792803328000),
  ((0, 1, 0, 4, 0), 928480959552661026242560),
  ((0, 1, 1, 0, 3), 1789564448753878533406720),
  ((0, 1, 1, 1, 2), 5854918443846341796823040),
  ((0, 1, 1, 2, 1), 7523024521733412067737600),
  ((0, 1, 1, 3, 0), 2863521120623655324221440),
  ((0, 1, 2, 0, 2), 1892836916486534416302080),
  ((0, 1, 2, 1, 1), 4728151645429099103518720),
  ((0, 1, 2, 2, 0), 2684504087946846504222720),
  ((0, 1, 3, 0, 1), 752838516351755008081920),
  ((0, 1, 3, 1, 0), 759691482564646309724160),
  ((0, 1, 4, 0, 0), 28175017749743288975360),
  ((0, 2, 0, 0, 3), 1259646508957029147607040),
  ((0, 2, 0, 1, 2), 4289952002928720541122560),
  ((0, 2, 0, 2, 1), 5199410826386815676579840),
  ((0, 2, 0, 3, 0), 1876006494054157543014400),
  ((0, 2, 1, 0, 2), 2932866929776594056642560),
  ((0, 2, 1, 1, 1), 7054030182550018384199680),
  ((0, 2, 1, 2, 0), 3775725225041066144563200),
  ((0, 2, 2, 0, 1), 2517226200658957576437760),
  ((0, 2, 2, 1, 0), 2493673764768694528901120),
  ((0, 2, 3, 0, 0), 905946047773782384312320),
  ((0, 3, 0, 0, 2), 865935602913244589588480),
  ((0, 3, 0, 1, 1), 1931522873660205936148480),
  ((0, 3, 0, 2, 0), 924629081275428618895360),
  ((0, 3, 1, 0, 1), 1020903062770740080148480),
  ((0, 3, 1, 1, 0), 775702559717711381790720),
  ((0, 3, 2, 0, 0), 424547927646137263063040),
  ((0, 4, 0, 0, 1), 127396646887176934522880),
  ((0, 4, 0, 1, 0), -37547457013680240066560),
  ((0, 4, 1, 0, 0), 225094275169974159933440),
  ((0, 5, 0, 0, 0), 31569559910382842150912),
  ((1, 0, 0, 0, 4), 450775253532598146170880),
  ((1, 0, 0, 1, 3), 2092914116575976855961600),
  ((1, 0, 0, 2, 2), 3475196548652158382243840),
  ((1, 0, 0, 3, 1), 2921292425015582345134080),
  ((1, 0, 0, 4, 0), 828361873638798411694080),
  ((1, 0, 1, 0, 3), 1833710718037938913935360),
  ((1, 0, 1, 1, 2), 5328568240406362938408960),
  ((1, 0, 1, 2, 1), 6574422913309113209323520),
  ((1, 0, 1, 3, 0), 2480168428274435704750080),
  ((1, 0, 2, 0, 2), 1860814103943227287797760),
  ((1, 0, 2, 1, 1), 4146312900086484846510080),
  ((1, 0, 2, 2, 0), 2257871114968339375718400),
  ((1, 0, 3, 0, 1), 829762646921528054906880),
  ((1, 0, 3, 1, 0), 720430052619859356549120),
  ((1, 0, 4, 0, 0), 147399101041418955489280),
  ((1, 1, 0, 0, 3), 2337008480095462804684800),
  ((1, 1, 0, 1, 2), 8130205908080374610657280),
  ((1, 1, 0, 2, 1), 10113415952626004881571840),
  ((1, 1, 0, 3, 0), 3732968413159479595499520),
  ((1, 1, 1, 0, 2), 5330850411319101646438400),
  ((1, 1, 1, 1, 1), 13207952562115383834705920),
  ((1, 1, 1, 2, 0), 7272480489085165822279680),
  ((1, 1, 2, 0, 1), 3747370312181460510965760),
  ((1, 1, 2, 1, 0), 3810448590132774415892480),
  ((1, 1, 3, 0, 0), 605664047950160100065280),
  ((1, 2, 0, 0, 2), 3443879405834227154944000),
  ((1, 2, 0, 1, 1), 8096695136877124580802560),
  ((1, 2, 0, 2, 0), 4200953362994379242864640),
  ((1, 2, 1, 0, 1), 5446496031725661349478400),
  ((1, 2, 1, 1, 0), 5214482499864495254405120),
  ((1, 2, 2, 0, 0), 2290624339880575196200960),
  ((1, 3, 0, 0, 1), 1220554730604456837120000),
  ((1, 3, 0, 1, 0), 849534167248068138762240),
  ((1, 3, 1, 0, 0), 759991670878951283097600),
  ((1, 4, 0, 0, 0), 60150171269116985344000),
  ((2, 0, 0, 0, 3), 1084621279704810753884160),
  ((2, 0, 0, 1, 2), 3598163342761185359953920),
  ((2, 0, 0, 2, 1), 4466875803093520495411200),
  ((2, 0, 0, 3, 0), 1657684209098899149291520),
  ((2, 0, 1, 0, 2), 2326210265056639093309440),
  ((2, 0, 1, 1, 1), 5590066420475228457533440),
  ((2, 0, 1, 2, 0), 3060056255793751181230080),
  ((2, 0, 2, 0, 1), 1512335633251216428236800),
  ((2, 0, 2, 1, 0), 1438854577410873380700160),
  ((2, 0, 3, 0, 0), 207009088874141763829760),
  ((2, 1, 0, 0, 2), 3489753309746875575828480),
  ((2, 1, 0, 1, 1), 8420504473667541422571520),
  ((2, 1, 0, 2, 0), 4500939782921107663749120),
  ((2, 1, 1, 0, 1), 5310057938400912689070080),
  ((2, 1, 1, 1, 0), 5297955372361186593996800),
  ((2, 1, 2, 0, 0), 1497012416395685716295680),
  ((2, 2, 0, 0, 1), 3133653005319894791618560),
  ((2, 2, 0, 1, 0), 2875229024556671744081920),
  ((2, 2, 1, 0, 0), 2087361900460674258042880),
  ((2, 3, 0, 0, 0), 233509633421207656202240),
  ((3, 0, 0, 0, 2), 1035744682492903776583680),
  ((3, 0, 0, 1, 1), 2495893987064644310138880),
  ((3, 0, 0, 2, 0), 1341991231057967805890560),
  ((3, 0, 1, 0, 1), 1482958601160465277255680),
  ((3, 0, 1, 1, 0), 1451109618117676578897920),
  ((3, 0, 2, 0, 0), 312205740462285820067840),
  ((3, 1, 0, 0, 1), 2349160172454728077148160),
  ((3, 1, 0, 1, 0), 2284281941944419378790400),
  ((3, 1, 1, 0, 0), 1323893007203225179258880),
  ((3, 2, 0, 0, 0), 602802813684599761141760),
  ((4, 0, 0, 0, 1), 541236287874873528483840),
  ((4, 0, 0, 1, 0), 527769167536256353894400),
  ((4, 0, 1, 0, 0), 253684416635960818565120),
  ((4, 1, 0, 0, 0), 375494820168715741429760),
  ((5, 0, 0, 0, 0), 69184929014982969163776)
]


private theorem polynomial44_degree : ∀ t ∈ polynomial44, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial45 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 14424808113043140677468160),
  ((0, 0, 0, 2, 3), 35439380773371517285171200),
  ((0, 0, 0, 3, 2), 40131418300178027060920320),
  ((0, 0, 0, 4, 1), 22351958245123168644628480),
  ((0, 0, 0, 5, 0), 3868787195323936949665792),
  ((0, 0, 1, 0, 4), 17557945764164893346365440),
  ((0, 0, 1, 1, 3), 60141742622849191567687680),
  ((0, 0, 1, 2, 2), 92262937674208822889021440),
  ((0, 0, 1, 3, 1), 71239312828461327843328000),
  ((0, 0, 1, 4, 0), 16536333764726960386211840),
  ((0, 0, 2, 0, 3), 31483551928514527960760320),
  ((0, 0, 2, 1, 2), 67244115869355592174796800),
  ((0, 0, 2, 2, 1), 78691481585143855280291840),
  ((0, 0, 2, 3, 0), 26253508279917782761472000),
  ((0, 0, 3, 0, 2), 21731551955527978650173440),
  ((0, 0, 3, 1, 1), 32266513243410726891028480),
  ((0, 0, 3, 2, 0), 18471668329222256449290240),
  ((0, 0, 4, 0, 1), 9297414399969050471956480),
  ((0, 0, 4, 1, 0), 4229375852824303066152960),
  ((0, 0, 5, 0, 0), 2371943436698309144608768),
  ((0, 1, 0, 0, 4), 12858239287482264343019520),
  ((0, 1, 0, 1, 3), 74784271363054809749913600),
  ((0, 1, 0, 2, 2), 120143717757990631364362240),
  ((0, 1, 0, 3, 1), 79915921115182998812098560),
  ((0, 1, 0, 4, 0), 14924078325968910438891520),
  ((0, 1, 1, 0, 3), 57266062360124113069015040),
  ((0, 1, 1, 1, 2), 187530436854392478561730560),
  ((0, 1, 1, 2, 1), 197550352601165352612659200),
  ((0, 1, 1, 3, 0), 54569825402155273593815040),
  ((0, 1, 2, 0, 2), 60570781327569101321666560),
  ((0, 1, 2, 1, 1), 156201664747952228102307840),
  ((0, 1, 2, 2, 0), 71563963203381178809712640),
  ((0, 1, 3, 0, 1), 24090832523256160258621440),
  ((0, 1, 3, 1, 0), 41145337249795377253580800),
  ((0, 1, 4, 0, 0), 901600567991785247211520),
  ((0, 2, 0, 0, 3), 40308688286624932723425280),
  ((0, 2, 0, 1, 2), 110204140986695268958208000),
  ((0, 2, 0, 2, 1), 94066874629523960737300480),
  ((0, 2, 0, 3, 0), 18961218379608761523240960),
  ((0, 2, 1, 0, 2), 93851741752851009812561920),
  ((0, 2, 1, 1, 1), 161867829933795817994321920),
  ((0, 2, 1, 2, 0), 59627188441712361996288000),
  ((0, 2, 2, 0, 1), 80551238421086642446008320),
  ((0, 2, 2, 1, 0), 60277080763313701089443840),
  ((0, 2, 3, 0, 0), 28990273528761036297994240),
  ((0, 3, 0, 0, 2), 27709939293223826866831360),
  ((0, 3, 0, 1, 1), 39057751379342618787840000),
  ((0, 3, 0, 2, 0), 8721078818596288641105920),
  ((0, 3, 1, 0, 1), 32668898008663682564751360),
  ((0, 3, 1, 1, 0), 26817274566361728344391680),
  ((0, 3, 2, 0, 0), 13585533684676392418017280),
  ((0, 4, 0, 0, 1), 4076692700389661904732160),
  ((0, 4, 0, 1, 0), 1924805480611743531008000),
  ((0, 4, 1, 0, 0), 7203016805439173117870080),
  ((0, 5, 0, 0, 0), 1010225917132250948829184),
  ((1, 0, 0, 0, 4), 14424808113043140677468160),
  ((1, 0, 0, 1, 3), 70878761546743034570342400),
  ((1, 0, 0, 2, 2), 120394254900534081182760960),
  ((1, 0, 0, 3, 1), 89407832980492674578513920),
  ((1, 0, 0, 4, 0), 19343935976619684748328960),
  ((1, 0, 1, 0, 3), 58678742977214045245931520),
  ((1, 0, 1, 1, 2), 170550698427607433357557760),
  ((1, 0, 1, 2, 1), 201830972057201267148062720),
  ((1, 0, 1, 3, 0), 62908492352412192258129920),
  ((1, 0, 2, 0, 2), 59546051326183273209528320),
  ((1, 0, 2, 1, 1), 126298931396287125719613440),
  ((1, 0, 2, 2, 0), 66871552359853511902494720),
  ((1, 0, 3, 0, 1), 26552404701488897757020160),
  ((1, 0, 3, 1, 0), 21217505609120311305830400),
  ((1, 0, 4, 0, 0), 4716771233325406575656960),
  ((1, 1, 0, 0, 3), 74784271363054809749913600),
  ((1, 1, 0, 1, 2), 240287435515981262728724480),
  ((1, 1, 0, 2, 1), 239747763345548996436295680),
  ((1, 1, 0, 3, 0), 59696313303875641755566080),
  ((1, 1, 1, 0, 2), 170587213162211252686028800),
  ((1, 1, 1, 1, 1), 385615114009067304538603520),
  ((1, 1, 1, 2, 0), 159851364011608081443061760),
  ((1, 1, 2, 0, 1), 119915849989806736350904320),
  ((1, 1, 2, 1, 0), 134267156318302796932710400),
  ((1, 1, 3, 0, 0), 19381249534405123202088960),
  ((1, 2, 0, 0, 2), 110204140986695268958208000),
  ((1, 2, 0, 1, 1), 188133749259047921474600960),
  ((1, 2, 0, 2, 0), 56883655138826284569722880),
  ((1, 2, 1, 0, 1), 174287873015221163183308800),
  ((1, 2, 1, 1, 0), 119911320200021585659166720),
  ((1, 2, 2, 0, 0), 73299978876178406278430720),
  ((1, 3, 0, 0, 1), 39057751379342618787840000),
  ((1, 3, 0, 1, 0), 17442157637192577282211840),
  ((1, 3, 1, 0, 0), 24319733468126441059123200),
  ((1, 4, 0, 0, 0), 1924805480611743531008000),
  ((2, 0, 0, 0, 3), 34707880950553944124293120),
  ((2, 0, 0, 1, 2), 113406666440128974972518400),
  ((2, 0, 0, 2, 1), 128168266256647653676810240),
  ((2, 0, 0, 3, 0), 37069450599991544853299200),
  ((2, 0, 1, 0, 2), 74438728481812450985902080),
  ((2, 0, 1, 1, 1), 174401989742018258345656320),
  ((2, 0, 1, 2, 0), 83562988228924896266158080),
  ((2, 0, 2, 0, 1), 48394740264038925703577600),
  ((2, 0, 2, 1, 0), 46973871900904945551933440),
  ((2, 0, 3, 0, 0), 6624290843972536442552320),
  ((2, 1, 0, 0, 2), 111672105911900018426511360),
  ((2, 1, 0, 1, 1), 235004967748917296092938240),
  ((2, 1, 0, 2, 0), 87615413858384592964157440),
  ((2, 1, 1, 0, 1), 169921854028829206050242560),
  ((2, 1, 1, 1, 0), 151562866772520561761320960),
  ((2, 1, 2, 0, 0), 47904397324661942921461760),
  ((2, 2, 0, 0, 1), 100276896170236633331793920),
  ((2, 2, 0, 1, 0), 57212126797124715403018240),
  ((2, 2, 1, 0, 0), 66795580814741576257372160),
  ((2, 3, 0, 0, 0), 7472308269478644998471680),
  ((3, 0, 0, 0, 2), 33143829839772920850677760),
  ((3, 0, 0, 1, 1), 77520866552309958196592640),
  ((3, 0, 0, 2, 0), 33832607893495895566581760),
  ((3, 0, 1, 0, 1), 47454675237134888872181760),
  ((3, 0, 1, 1, 0), 44400042005134428130508800),
  ((3, 0, 2, 0, 0), 9990583694793146242170880),
  ((3, 1, 0, 0, 1), 75173125518551298468741120),
  ((3, 1, 0, 1, 0), 55838201109017902417182720),
  ((3, 1, 1, 0, 0), 42364576230503205736284160),
  ((3, 2, 0, 0, 0), 19289690037907192356536320),
  ((4, 0, 0, 0, 1), 17319561211995952911482880),
  ((4, 0, 0, 1, 0), 14452223803279553525186560),
  ((4, 0, 1, 0, 0), 8117901332350746194083840),
  ((4, 1, 0, 0, 0), 12015834245398903725752320),
  ((5, 0, 0, 0, 0), 2213917728479455013240832)
]


private theorem polynomial45_degree : ∀ t ∈ polynomial45, degree t.1 = 5 := by decide +kernel

private theorem polynomial45_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial45 x :=
  eval_nonnegative polynomial45 (by decide +kernel) x hx


private noncomputable def polynomial46 : Polynomial := [
  ((0, 0, 0, 0, 5), 3824902917945153936162816),
  ((0, 0, 0, 1, 4), 15991376938604017011916800),
  ((0, 0, 0, 2, 3), 32497668654001382364282880),
  ((0, 0, 0, 3, 2), 33174818049628402079498240),
  ((0, 0, 0, 4, 1), 20532651460306975095521280),
  ((0, 0, 0, 5, 0), 4660753841439589101731840),
  ((0, 0, 1, 0, 4), 17557945764164893346365440),
  ((0, 0, 1, 1, 3), 63017422885574270066360320),
  ((0, 0, 1, 2, 2), 87842618740901344245186560),
  ((0, 0, 1, 3, 1), 70779854081957165719879680),
  ((0, 0, 1, 4, 0), 20099958457954341843107840),
  ((0, 0, 2, 0, 3), 31483551928514527960760320),
  ((0, 0, 2, 1, 2), 73917450411142083027927040),
  ((0, 0, 2, 2, 1), 82913835265757607362560000),
  ((0, 0, 2, 3, 0), 30740841267768556613795840),
  ((0, 0, 3, 0, 2), 21731551955527978650173440),
  ((0, 0, 3, 1, 1), 40442193963565293523435520),
  ((0, 0, 3, 2, 0), 20586272346059307587993600),
  ((0, 0, 4, 0, 1), 9297414399969050471956480),
  ((0, 0, 4, 1, 0), 7557151137656820885094400),
  ((0, 0, 5, 0, 0), 2371943436698309144608768),
  ((0, 1, 0, 0, 4), 14424808113043140677468160),
  ((0, 1, 0, 1, 3), 66973251730431259390771200),
  ((0, 1, 0, 2, 2), 111206289556869068231802880),
  ((0, 1, 0, 3, 1), 93481357600498635044290560),
  ((0, 1, 0, 4, 0), 26507579956441549174210560),
  ((0, 1, 1, 0, 3), 60141742622849191567687680),
  ((0, 1, 1, 1, 2), 181521313842442812994355200),
  ((0, 1, 1, 2, 1), 226538173470670341663621120),
  ((0, 1, 1, 3, 0), 86016254845887168873758720),
  ((0, 1, 2, 0, 2), 67244115869355592174796800),
  ((0, 1, 2, 1, 1), 158564261592623193018859520),
  ((0, 1, 2, 2, 0), 89063327308802378988257280),
  ((0, 1, 3, 0, 1), 32266513243410726891028480),
  ((0, 1, 3, 1, 0), 32741336067093648543580160),
  ((0, 1, 4, 0, 0), 4229375852824303066152960),
  ((0, 2, 0, 0, 3), 35439380773371517285171200),
  ((0, 2, 0, 1, 2), 120644792043077531001159680),
  ((0, 2, 0, 2, 1), 151018345821382015335792640),
  ((0, 2, 0, 3, 0), 56371327261717385938206720),
  ((0, 2, 1, 0, 2), 92262937674208822889021440),
  ((0, 2, 1, 1, 1), 229885524369602614447308800),
  ((0, 2, 1, 2, 0), 129080246382227769702481920),
  ((0, 2, 2, 0, 1), 78691481585143855280291840),
  ((0, 2, 2, 1, 0), 85957086476125517759119360),
  ((0, 2, 3, 0, 0), 18471668329222256449290240),
  ((0, 3, 0, 0, 2), 40131418300178027060920320),
  ((0, 3, 0, 1, 1), 98899744845802350344929280),
  ((0, 3, 0, 2, 0), 54320079584814955998740480),
  ((0, 3, 1, 0, 1), 71239312828461327843328000),
  ((0, 3, 1, 1, 0), 77720844715660409495879680),
  ((0, 3, 2, 0, 0), 26253508279917782761472000),
  ((0, 4, 0, 0, 1), 22351958245123168644628480),
  ((0, 4, 0, 1, 0), 23763793627270459057766400),
  ((0, 4, 1, 0, 0), 16536333764726960386211840),
  ((0, 5, 0, 0, 0), 3868787195323936949665792),
  ((1, 0, 0, 0, 4), 14424808113043140677468160),
  ((1, 0, 0, 1, 3), 66973251730431259390771200),
  ((1, 0, 0, 2, 2), 111206289556869068231802880),
  ((1, 0, 0, 3, 1), 93481357600498635044290560),
  ((1, 0, 0, 4, 0), 26507579956441549174210560),
  ((1, 0, 1, 0, 3), 58678742977214045245931520),
  ((1, 0, 1, 1, 2), 170514183693003614029086720),
  ((1, 0, 1, 2, 1), 210381533225891622698352640),
  ((1, 0, 1, 3, 0), 79365389704781942552002560),
  ((1, 0, 2, 0, 2), 59546051326183273209528320),
  ((1, 0, 2, 1, 1), 132682012802767515088322560),
  ((1, 0, 2, 2, 0), 72251875678986860022988800),
  ((1, 0, 3, 0, 1), 26552404701488897757020160),
  ((1, 0, 3, 1, 0), 23053761683835499409571840),
  ((1, 0, 4, 0, 0), 4716771233325406575656960),
  ((1, 1, 0, 0, 3), 70878761546743034570342400),
  ((1, 1, 0, 1, 2), 241289584086155062002319360),
  ((1, 1, 0, 2, 1), 302036691642764030671585280),
  ((1, 1, 0, 3, 0), 112742654523434771876413440),
  ((1, 1, 1, 0, 2), 170550698427607433357557760),
  ((1, 1, 1, 1, 1), 421708774219737764053647360),
  ((1, 1, 1, 2, 0), 235407772382535566984478720),
  ((1, 1, 2, 0, 1), 126298931396287125719613440),
  ((1, 1, 2, 1, 0), 133219053121111250677268480),
  ((1, 1, 3, 0, 0), 21217505609120311305830400),
  ((1, 2, 0, 0, 2), 120394254900534081182760960),
  ((1, 2, 0, 1, 1), 296699234537407051034787840),
  ((1, 2, 0, 2, 0), 162960238754444867996221440),
  ((1, 2, 1, 0, 1), 201830972057201267148062720),
  ((1, 2, 1, 1, 0), 217599590102865072105717760),
  ((1, 2, 2, 0, 0), 66871552359853511902494720),
  ((1, 3, 0, 0, 1), 89407832980492674578513920),
  ((1, 3, 0, 1, 0), 95055174509081836231065600),
  ((1, 3, 1, 0, 0), 62908492352412192258129920),
  ((1, 4, 0, 0, 0), 19343935976619684748328960),
  ((2, 0, 0, 0, 3), 34707880950553944124293120),
  ((2, 0, 0, 1, 2), 115141226968357931518525440),
  ((2, 0, 0, 2, 1), 142940025698992655853158400),
  ((2, 0, 0, 3, 0), 53045894691164772777328640),
  ((2, 0, 1, 0, 2), 74438728481812450985902080),
  ((2, 0, 1, 1, 1), 178882125455207310641070080),
  ((2, 0, 1, 2, 0), 97921800185400037799362560),
  ((2, 0, 2, 0, 1), 48394740264038925703577600),
  ((2, 0, 2, 1, 0), 46043346477147948182405120),
  ((2, 0, 3, 0, 0), 6624290843972536442552320),
  ((2, 1, 0, 0, 2), 113406666440128974972518400),
  ((2, 1, 0, 1, 1), 277668097277673318614302720),
  ((2, 1, 0, 2, 0), 151583878563484881785978880),
  ((2, 1, 1, 0, 1), 174401989742018258345656320),
  ((2, 1, 1, 1, 0), 182689086143179023303311360),
  ((2, 1, 2, 0, 0), 46973871900904945551933440),
  ((2, 2, 0, 0, 1), 128168266256647653676810240),
  ((2, 2, 0, 1, 0), 134801289741564676155637760),
  ((2, 2, 1, 0, 0), 83562988228924896266158080),
  ((2, 3, 0, 0, 0), 37069450599991544853299200),
  ((3, 0, 0, 0, 2), 33143829839772920850677760),
  ((3, 0, 0, 1, 1), 79868607586068617924444160),
  ((3, 0, 0, 2, 0), 42943719393854969788497920),
  ((3, 0, 1, 0, 1), 47454675237134888872181760),
  ((3, 0, 1, 1, 0), 46435507779765650524733440),
  ((3, 0, 2, 0, 0), 9990583694793146242170880),
  ((3, 1, 0, 0, 1), 77520866552309958196592640),
  ((3, 1, 0, 1, 0), 79492230464965679849144320),
  ((3, 1, 1, 0, 0), 44400042005134428130508800),
  ((3, 2, 0, 0, 0), 33832607893495895566581760),
  ((4, 0, 0, 0, 1), 17319561211995952911482880),
  ((4, 0, 0, 1, 0), 16888613361160203324620800),
  ((4, 0, 1, 0, 0), 8117901332350746194083840),
  ((4, 1, 0, 0, 0), 14452223803279553525186560),
  ((5, 0, 0, 0, 0), 2213917728479455013240832)
]


private theorem polynomial46_degree : ∀ t ∈ polynomial46, degree t.1 = 5 := by decide +kernel

private theorem polynomial46_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial46 x :=
  eval_nonnegative polynomial46 (by decide +kernel) x hx


private theorem polynomial44_split_1_3 (x : Point) :
    eval (splitRaw 1 3 polynomial44) x = eval polynomial45 x :=
  eval_eq_of_pack (splitRaw 1 3 polynomial44) polynomial45
    (splitRaw_homogeneous polynomial44 1 3 (by decide) polynomial44_degree)
    polynomial45_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial44_split_3_1 (x : Point) :
    eval (splitRaw 3 1 polynomial44) x = eval polynomial46 x :=
  eval_eq_of_pack (splitRaw 3 1 polynomial44) polynomial46
    (splitRaw_homogeneous polynomial44 3 1 (by decide) polynomial44_degree)
    polynomial46_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial44_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial44 x := by
  exact splitRaw_nonnegative 1 3 (by decide) polynomial44
    (summed_exponents_le_five polynomial44_degree (by decide))
    (summed_exponents_le_five polynomial44_degree (by decide))
    (fun z hz => (polynomial44_split_1_3 z).symm ▸ polynomial45_nonnegative z hz)
    (fun z hz => (polynomial44_split_3_1 z).symm ▸ polynomial46_nonnegative z hz) x hx


private theorem polynomial36_split_2_3 (x : Point) :
    eval (splitRaw 2 3 polynomial36) x = eval polynomial37 x :=
  eval_eq_of_pack (splitRaw 2 3 polynomial36) polynomial37
    (splitRaw_homogeneous polynomial36 2 3 (by decide) polynomial36_degree)
    polynomial37_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial36_split_3_2 (x : Point) :
    eval (splitRaw 3 2 polynomial36) x = eval polynomial44 x :=
  eval_eq_of_pack (splitRaw 3 2 polynomial36) polynomial44
    (splitRaw_homogeneous polynomial36 3 2 (by decide) polynomial36_degree)
    polynomial44_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial36_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial36 x := by
  exact splitRaw_nonnegative 2 3 (by decide) polynomial36
    (summed_exponents_le_five polynomial36_degree (by decide))
    (summed_exponents_le_five polynomial36_degree (by decide))
    (fun z hz => (polynomial36_split_2_3 z).symm ▸ polynomial37_nonnegative z hz)
    (fun z hz => (polynomial36_split_3_2 z).symm ▸ polynomial44_nonnegative z hz) x hx


private theorem polynomial26_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial26) x = eval polynomial27 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial26) polynomial27
    (splitRaw_homogeneous polynomial26 0 2 (by decide) polynomial26_degree)
    polynomial27_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial26_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial26) x = eval polynomial36 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial26) polynomial36
    (splitRaw_homogeneous polynomial26 2 0 (by decide) polynomial26_degree)
    polynomial36_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial26_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial26 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial26
    (summed_exponents_le_five polynomial26_degree (by decide))
    (summed_exponents_le_five polynomial26_degree (by decide))
    (fun z hz => (polynomial26_split_0_2 z).symm ▸ polynomial27_nonnegative z hz)
    (fun z hz => (polynomial26_split_2_0 z).symm ▸ polynomial36_nonnegative z hz) x hx


private theorem polynomial2_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial2) x = eval polynomial3 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial2) polynomial3
    (splitRaw_homogeneous polynomial2 0 1 (by decide) polynomial2_degree)
    polynomial3_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial2_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial2) x = eval polynomial26 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial2) polynomial26
    (splitRaw_homogeneous polynomial2 1 0 (by decide) polynomial2_degree)
    polynomial26_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial2_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial2 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial2
    (summed_exponents_le_five polynomial2_degree (by decide))
    (summed_exponents_le_five polynomial2_degree (by decide))
    (fun z hz => (polynomial2_split_0_1 z).symm ▸ polynomial3_nonnegative z hz)
    (fun z hz => (polynomial2_split_1_0 z).symm ▸ polynomial26_nonnegative z hz) x hx


private noncomputable def polynomial47 : Polynomial := [
  ((0, 0, 0, 0, 5), 3647711675591615616),
  ((0, 0, 0, 1, 4), 24214544193238520640),
  ((0, 0, 0, 2, 3), 86249247269223189760),
  ((0, 0, 0, 3, 2), 201737099611819973120),
  ((0, 0, 0, 4, 1), 258893748477147486720),
  ((0, 0, 0, 5, 0), 129163716676978992128),
  ((0, 0, 1, 0, 4), 18238558377958078080),
  ((0, 0, 1, 1, 3), 91277276025139345920),
  ((0, 0, 1, 2, 2), 292497373644225359360),
  ((0, 0, 1, 3, 1), 555956598472557946880),
  ((0, 0, 1, 4, 0), 373216129061694960640),
  ((0, 0, 2, 0, 3), 30896216008101419520),
  ((0, 0, 2, 1, 2), 160993311135538818560),
  ((0, 0, 2, 2, 1), 577566978400415800320),
  ((0, 0, 2, 3, 0), 626659554693757921280),
  ((0, 0, 3, 0, 2), 19734414512471946240),
  ((0, 0, 3, 1, 1), 210398492300975892480),
  ((0, 0, 3, 2, 0), 437874887277775841280),
  ((0, 0, 4, 0, 1), 34188616800694973440),
  ((0, 0, 4, 1, 0), 178442911123894973440),
  ((0, 0, 5, 0, 0), 30759571593957984256),
  ((0, 1, 0, 0, 4), 12262572562677635520),
  ((0, 1, 0, 1, 3), 10056057511832312320),
  ((0, 1, 0, 2, 2), -20216551547009200640),
  ((0, 1, 0, 3, 1), 76338203036525946880),
  ((0, 1, 0, 4, 0), 100613674738494960640),
  ((0, 1, 1, 0, 3), 43469389502895805440),
  ((0, 1, 1, 1, 2), -3317231951391482880),
  ((0, 1, 1, 2, 1), 164516174652735600640),
  ((0, 1, 1, 3, 0), 377432417854715842560),
  ((0, 1, 2, 0, 2), -9101419573818721280),
  ((0, 1, 2, 1, 1), -56443397085168322560),
  ((0, 1, 2, 2, 0), 227938752534127523840),
  ((0, 1, 3, 0, 1), -34175196073252106240),
  ((0, 1, 3, 1, 0), 87700935042779893760),
  ((0, 1, 4, 0, 0), 9543563646589921280),
  ((0, 2, 0, 0, 3), 38441360746979649280),
  ((0, 2, 0, 1, 2), 16899319595617717760),
  ((0, 2, 0, 2, 1), 50008870097946680320),
  ((0, 2, 0, 3, 0), 176205068377725921280),
  ((0, 2, 1, 0, 2), 48089045917494737920),
  ((0, 2, 1, 1, 1), 36778580617989437440),
  ((0, 2, 1, 2, 0), 324908898245231523840),
  ((0, 2, 2, 0, 1), 35408180661700720640),
  ((0, 2, 2, 1, 0), 310236666355273840640),
  ((0, 2, 3, 0, 0), 89975502903547842560),
  ((0, 3, 0, 0, 2), 26426257413123919360),
  ((0, 3, 0, 1, 1), -8820192986638161920),
  ((0, 3, 0, 2, 0), 40400863785761761280),
  ((0, 3, 1, 0, 1), 3365577755165839360),
  ((0, 3, 1, 1, 0), 90304685511551733760),
  ((0, 3, 2, 0, 0), 32697011487565762560),
  ((0, 4, 0, 0, 1), 3887837124242460160),
  ((0, 4, 0, 1, 0), 24951910862894986240),
  ((0, 4, 1, 0, 0), 14884521708789934080),
  ((0, 5, 0, 0, 0), 963426510936976384),
  ((1, 0, 0, 0, 4), 15250565470317856800),
  ((1, 0, 0, 1, 3), 50666666768485829120),
  ((1, 0, 0, 2, 2), 136140411048608079360),
  ((1, 0, 0, 3, 1), 316147400754541946880),
  ((1, 0, 0, 4, 0), 236914901900094960640),
  ((1, 0, 1, 0, 3), 58211811507364058880),
  ((1, 0, 1, 1, 2), 128186830557295057920),
  ((1, 0, 1, 2, 1), 420884093961156720640),
  ((1, 0, 1, 3, 0), 497205121284347842560),
  ((1, 0, 2, 0, 2), 41793614225242768640),
  ((1, 0, 2, 1, 1), 205525842863783639040),
  ((1, 0, 2, 2, 0), 511115753658100643840),
  ((1, 0, 3, 0, 1), 2646816475845893120),
  ((1, 0, 3, 1, 0), 168690000072765788160),
  ((1, 0, 4, 0, 0), 21866090223642447360),
  ((1, 1, 0, 0, 3), 65756956246242288640),
  ((1, 1, 0, 1, 2), -15907160982626042880),
  ((1, 1, 0, 2, 1), -106674014341312399360),
  ((1, 1, 0, 3, 0), 46750634968315842560),
  ((1, 1, 1, 0, 2), 122965364910564436480),
  ((1, 1, 1, 1, 1), -57116250557370961920),
  ((1, 1, 1, 2, 0), 111613397488105287680),
  ((1, 1, 2, 0, 1), -41243934714931440640),
  ((1, 1, 2, 1, 0), -106206344489798635520),
  ((1, 1, 3, 0, 0), -58938536301462210560),
  ((1, 2, 0, 0, 2), 130918945401877457920),
  ((1, 2, 0, 1, 1), 49557763783941437440),
  ((1, 2, 0, 2, 0), 41487445035631523840),
  ((1, 2, 1, 0, 1), 113196982187695477760),
  ((1, 2, 1, 1, 0), 21093329213359124480),
  ((1, 2, 2, 0, 0), 15253101839385564160),
  ((1, 3, 0, 0, 1), 58945400197149839360),
  ((1, 3, 0, 1, 0), -13596077214848266240),
  ((1, 3, 1, 0, 0), -9089753513044264960),
  ((1, 4, 0, 0, 0), -1145857452810065920),
  ((2, 0, 0, 0, 3), 30992191938401586880),
  ((2, 0, 0, 1, 2), 28069917393667253760),
  ((2, 0, 0, 2, 1), 78552519904961080320),
  ((2, 0, 0, 3, 0), 135988939063165921280),
  ((2, 0, 1, 0, 2), 72632582981984598400),
  ((2, 0, 1, 1, 1), 79121000270001059840),
  ((2, 0, 1, 2, 0), 173152662878263203840),
  ((2, 0, 2, 0, 1), 28774381001595769600),
  ((2, 0, 2, 1, 0), 75937204529576663040),
  ((2, 0, 3, 0, 0), -9162858356182105600),
  ((2, 1, 0, 0, 2), 117195248570301943040),
  ((2, 1, 0, 1, 1), 1136960730079959040),
  ((2, 1, 0, 2, 0), -61661491432971356160),
  ((2, 1, 1, 0, 1), 159241906463270438400),
  ((2, 1, 1, 1, 0), -28916902443315793920),
  ((2, 1, 2, 0, 0), -26618182819780876800),
  ((2, 2, 0, 0, 1), 158673426098230458880),
  ((2, 2, 0, 1, 0), 32744588989655562240),
  ((2, 2, 1, 0, 0), 58698454831532582400),
  ((2, 3, 0, 0, 0), 28217440224469867520),
  ((3, 0, 0, 0, 2), 31637971925381090240),
  ((3, 0, 0, 1, 1), 13376326833346836480),
  ((3, 0, 0, 2, 0), 18581861907548641280),
  ((3, 0, 1, 0, 1), 56676008532225066240),
  ((3, 0, 1, 1, 0), 22766185301790248960),
  ((3, 0, 2, 0, 0), 8364902326426871040),
  ((3, 1, 0, 0, 1), 99975690231103296000),
  ((3, 1, 0, 1, 0), 8368646788483215360),
  ((3, 1, 1, 0, 0), 61435498139546708480),
  ((3, 2, 0, 0, 0), 57251174745305100800),
  ((4, 0, 0, 0, 1), 19581462345416045280),
  ((4, 0, 0, 1, 0), 3891854011284183040),
  ((4, 0, 1, 0, 0), 16113422116003740480),
  ((4, 1, 0, 0, 0), 28334990220723297920),
  ((5, 0, 0, 0, 0), 4444841233672703840)
]


private theorem polynomial47_degree : ∀ t ∈ polynomial47, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial48 : Polynomial := [
  ((0, 0, 0, 0, 5), 116726773618931699712),
  ((0, 0, 0, 1, 4), 774865414183632660480),
  ((0, 0, 0, 2, 3), 2759975912615142072320),
  ((0, 0, 0, 3, 2), 6455587187578239139840),
  ((0, 0, 0, 4, 1), 8284599951268719575040),
  ((0, 0, 0, 5, 0), 4133238933663327748096),
  ((0, 0, 1, 0, 4), 583633868094658498560),
  ((0, 0, 1, 1, 3), 2920872832804459069440),
  ((0, 0, 1, 2, 2), 9359915956615211499520),
  ((0, 0, 1, 3, 1), 17790611151121854300160),
  ((0, 0, 1, 4, 0), 11942916129974238740480),
  ((0, 0, 2, 0, 3), 988678912259245424640),
  ((0, 0, 2, 1, 2), 5151785956337242193920),
  ((0, 0, 2, 2, 1), 18482143308813305610240),
  ((0, 0, 2, 3, 0), 20053105750200253480960),
  ((0, 0, 3, 0, 2), 631501264399102279680),
  ((0, 0, 3, 1, 1), 6732751753631228559360),
  ((0, 0, 3, 2, 0), 14011996392888826920960),
  ((0, 0, 4, 0, 1), 1094035737622239150080),
  ((0, 0, 4, 1, 0), 5710173155964639150080),
  ((0, 0, 5, 0, 0), 984306291006655496192),
  ((0, 1, 0, 0, 4), 440210208527927877120),
  ((0, 1, 0, 1, 3), 971563588485090263040),
  ((0, 1, 0, 2, 2), 1854781752025582059520),
  ((0, 1, 0, 3, 1), 6279769660657086300160),
  ((0, 1, 0, 4, 0), 5400457226217438740480),
  ((0, 1, 1, 0, 3), 1626899216164157829120),
  ((0, 1, 1, 1, 2), 1997913577694457200640),
  ((0, 1, 1, 2, 1), 9366404297822277140480),
  ((0, 1, 1, 3, 0), 13994200626225018961920),
  ((0, 1, 2, 0, 2), 523075114422784757760),
  ((0, 1, 2, 1, 1), 2385319132457845063680),
  ((0, 1, 2, 2, 0), 11824872099075650682880),
  ((0, 1, 3, 0, 1), -504454073558499409920),
  ((0, 1, 3, 1, 0), 4102254961848730910720),
  ((0, 1, 4, 0, 0), 502554461923717898240),
  ((0, 2, 0, 0, 3), 1081524071452988198400),
  ((0, 2, 0, 1, 2), 232496608053271429120),
  ((0, 2, 0, 2, 1), 175099005292762890240),
  ((0, 2, 0, 3, 0), 2871557139273661480960),
  ((0, 2, 1, 0, 2), 1949495950480350182400),
  ((0, 2, 1, 1, 1), 470266642644956282880),
  ((0, 2, 1, 2, 0), 4877399668892800122880),
  ((0, 2, 2, 0, 1), 183509015586920396800),
  ((0, 2, 2, 1, 0), 2239740211160414945280),
  ((0, 2, 3, 0, 0), 174992865967228211200),
  ((0, 3, 0, 0, 2), 1224713693242737642240),
  ((0, 3, 0, 1, 1), 221003433442920284160),
  ((0, 3, 0, 2, 0), 155234717183882280960),
  ((0, 3, 1, 0, 1), 1329921899753427287040),
  ((0, 3, 1, 1, 0), 420989190333541253120),
  ((0, 3, 2, 0, 0), 118787331334389283840),
  ((0, 4, 0, 0, 1), 682127631992284199360),
  ((0, 4, 0, 1, 0), 112721846874939361280),
  ((0, 4, 1, 0, 0), 284084286565657400960),
  ((0, 5, 0, 0, 0), 118066015482297880544),
  ((1, 0, 0, 0, 4), 488018095050171417600),
  ((1, 0, 0, 1, 3), 1621333336591546531840),
  ((1, 0, 0, 2, 2), 4356493153555458539520),
  ((1, 0, 0, 3, 1), 10116716824145342300160),
  ((1, 0, 0, 4, 0), 7581276860803038740480),
  ((1, 0, 1, 0, 3), 1862777968235649884160),
  ((1, 0, 1, 1, 2), 4101978577833441853440),
  ((1, 0, 1, 2, 1), 13468291006757015060480),
  ((1, 0, 1, 3, 0), 15910563881099130961920),
  ((1, 0, 2, 0, 2), 1337395655207768596480),
  ((1, 0, 2, 1, 1), 6576826971641076449280),
  ((1, 0, 2, 2, 0), 16355704117059220602880),
  ((1, 0, 3, 0, 1), 84698127227068579840),
  ((1, 0, 3, 1, 0), 5398080002328505221120),
  ((1, 0, 4, 0, 0), 699714887156558315520),
  ((1, 1, 0, 0, 3), 2043861441968727398400),
  ((1, 1, 0, 1, 2), 643722780875335434240),
  ((1, 1, 0, 2, 1), 806896407497756180480),
  ((1, 1, 0, 3, 0), 5099656209514362961920),
  ((1, 1, 1, 0, 2), 4291688493992538132480),
  ((1, 1, 1, 1, 1), 1618011999722098524160),
  ((1, 1, 1, 2, 0), 7326699571914107125760),
  ((1, 1, 2, 0, 1), 260877236612161576960),
  ((1, 1, 2, 1, 0), 730689033109675048960),
  ((1, 1, 3, 0, 0), -1236228048221222748160),
  ((1, 2, 0, 0, 2), 3681786866548996917760),
  ((1, 2, 0, 1, 1), 735685325953134919680),
  ((1, 2, 0, 2, 0), -208719616861322117120),
  ((1, 2, 1, 0, 1), 4813670565687292426240),
  ((1, 2, 1, 1, 0), 252464641856786268160),
  ((1, 2, 2, 0, 0), -103108454567164610560),
  ((1, 3, 0, 0, 1), 3018180689874339304960),
  ((1, 3, 0, 1, 0), 370265828700196945920),
  ((1, 3, 1, 0, 0), 1428269356130703948800),
  ((1, 4, 0, 0, 0), 725213428566603364800),
  ((2, 0, 0, 0, 3), 991750142028850780160),
  ((2, 0, 0, 1, 2), 898237356597352120320),
  ((2, 0, 0, 2, 1), 2513680636958754570240),
  ((2, 0, 0, 3, 0), 4351646050021309480960),
  ((2, 0, 1, 0, 2), 2324242655423507148800),
  ((2, 0, 1, 1, 1), 2531872008640033914880),
  ((2, 0, 1, 2, 0), 5540885212104422522880),
  ((2, 0, 2, 0, 1), 920780192051064627200),
  ((2, 0, 2, 1, 0), 2429990544946453217280),
  ((2, 0, 3, 0, 0), -293211467397827379200),
  ((2, 1, 0, 0, 2), 3393746629543123420160),
  ((2, 1, 0, 1, 1), 660255059681927495680),
  ((2, 1, 0, 2, 0), -94654491365206917120),
  ((2, 1, 1, 0, 1), 5268318912959130193920),
  ((2, 1, 1, 1, 0), 630106455392879247360),
  ((2, 1, 2, 0, 0), -24375613448004218880),
  ((2, 2, 0, 0, 1), 4608714166912292948480),
  ((2, 2, 0, 1, 0), 649613227382482452480),
  ((2, 2, 1, 0, 0), 2717483855569561205760),
  ((2, 3, 0, 0, 0), 1657717272485807983360),
  ((3, 0, 0, 0, 2), 1012415101612194887680),
  ((3, 0, 0, 1, 1), 428042458667098767360),
  ((3, 0, 0, 2, 0), 594619581041556520960),
  ((3, 0, 1, 0, 1), 1813632273031202119680),
  ((3, 0, 1, 1, 0), 728517929657287966720),
  ((3, 0, 2, 0, 0), 267676874445659873280),
  ((3, 1, 0, 0, 1), 2852824633804279633920),
  ((3, 1, 0, 1, 0), 382977005337919160320),
  ((3, 1, 1, 0, 0), 2014226985656986726400),
  ((3, 2, 0, 0, 0), 1720316383719402647040),
  ((4, 0, 0, 0, 1), 626606795053313448960),
  ((4, 0, 0, 1, 0), 124539328361093857280),
  ((4, 0, 1, 0, 0), 515629507712119695360),
  ((4, 1, 0, 0, 0), 808947142225389073920),
  ((5, 0, 0, 0, 0), 142234919477526522880)
]


private theorem polynomial48_degree : ∀ t ∈ polynomial48, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial49 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 24795693253876245135360),
  ((0, 0, 0, 2, 3), 88319229203684546314240),
  ((0, 0, 0, 3, 2), 206578790002503652474880),
  ((0, 0, 0, 4, 1), 265107198440599026401280),
  ((0, 0, 0, 5, 0), 132263645877226487939072),
  ((0, 0, 1, 0, 4), 17146431410317278658560),
  ((0, 0, 1, 1, 3), 72675298710336089620480),
  ((0, 0, 1, 2, 2), 219462545762730720624640),
  ((0, 0, 1, 3, 1), 446517247604275145605120),
  ((0, 0, 1, 4, 0), 312387087852436439695360),
  ((0, 0, 2, 0, 3), 30745656180189968711680),
  ((0, 0, 2, 1, 2), 81216015126144289341440),
  ((0, 0, 2, 2, 1), 275712919620232601927680),
  ((0, 0, 2, 3, 0), 322522525450565551390720),
  ((0, 0, 3, 0, 2), 21222218706570291650560),
  ((0, 0, 3, 1, 1), 65077972770317750763520),
  ((0, 0, 3, 2, 0), 146012821212376106270720),
  ((0, 0, 4, 0, 1), 9079506249969775851520),
  ((0, 0, 4, 1, 0), 28782601922515958824960),
  ((0, 0, 5, 0, 0), 2316351012400692524032),
  ((0, 1, 0, 0, 4), 14086726672893692067840),
  ((0, 1, 0, 1, 3), 31090034831522888417280),
  ((0, 1, 0, 2, 2), 59353016064818625904640),
  ((0, 1, 0, 3, 1), 200952629141026761605120),
  ((0, 1, 0, 4, 0), 172814631238958039695360),
  ((0, 1, 1, 0, 3), 58732170530126163640320),
  ((0, 1, 1, 1, 2), 42266181737116682158080),
  ((0, 1, 1, 2, 1), 162772811285120533135360),
  ((0, 1, 1, 3, 0), 305501709371830110781440),
  ((0, 1, 2, 0, 2), 65668081903667570483200),
  ((0, 1, 2, 1, 1), 37308689534894968668160),
  ((0, 1, 2, 2, 0), 152455337436996407132160),
  ((0, 1, 3, 0, 1), 31510266839268287979520),
  ((0, 1, 3, 1, 0), 23384109822756817469440),
  ((0, 1, 4, 0, 0), 4130249856273733463040),
  ((0, 2, 0, 0, 3), 34608770286495622348800),
  ((0, 2, 0, 1, 2), 7439891457704685731840),
  ((0, 2, 0, 2, 1), 5603168169368412487680),
  ((0, 2, 0, 3, 0), 91889828456757167390720),
  ((0, 2, 1, 0, 2), 90100525072469553602560),
  ((0, 2, 1, 1, 1), 19295231497569459240960),
  ((0, 2, 1, 2, 0), 74698880832503648092160),
  ((0, 2, 2, 0, 1), 76847149985492046172160),
  ((0, 2, 2, 1, 0), 25134544643197469327360),
  ((0, 2, 3, 0, 0), 18038738602756109813760),
  ((0, 3, 0, 0, 2), 39190838183767604551680),
  ((0, 3, 0, 1, 1), 7072109870173449093120),
  ((0, 3, 0, 2, 0), 4967510949884232990720),
  ((0, 3, 1, 0, 1), 69569641434044265472000),
  ((0, 3, 1, 1, 0), 12660080304539811184640),
  ((0, 3, 2, 0, 0), 25638191679607209728000),
  ((0, 4, 0, 0, 1), 21828084223753094379520),
  ((0, 4, 0, 1, 0), 3607099099998059560960),
  ((0, 4, 1, 0, 0), 16148763442116172252160),
  ((0, 5, 0, 0, 0), 3778112495433532177408),
  ((1, 0, 0, 0, 4), 15616579041605485363200),
  ((1, 0, 0, 1, 3), 51882666770929489018880),
  ((1, 0, 0, 2, 2), 139407780913774673264640),
  ((1, 0, 0, 3, 1), 323734938372650953605120),
  ((1, 0, 0, 4, 0), 242600859545697239695360),
  ((1, 0, 1, 0, 3), 61540452036693623111680),
  ((1, 0, 1, 1, 2), 94375252656450337505280),
  ((1, 0, 1, 2, 1), 295930436490792387215360),
  ((1, 0, 1, 3, 0), 393821695698267998781440),
  ((1, 0, 2, 0, 2), 72185010167130940456960),
  ((1, 0, 2, 1, 1), 103397586919379524648960),
  ((1, 0, 2, 2, 0), 233770666275141881692160),
  ((1, 0, 3, 0, 1), 39494330042544231956480),
  ((1, 0, 3, 1, 0), 51767088778550603939840),
  ((1, 0, 4, 0, 0), 7380030407867989145600),
  ((1, 1, 0, 0, 3), 65403566142999276748800),
  ((1, 1, 0, 1, 2), 20599128988010733895680),
  ((1, 1, 0, 2, 1), 25820685039928197775360),
  ((1, 1, 0, 3, 0), 163188998704459614781440),
  ((1, 1, 1, 0, 2), 177266908049260559564800),
  ((1, 1, 1, 1, 1), 47016353905375256248320),
  ((1, 1, 1, 2, 0), 114198249426939092664320),
  ((1, 1, 2, 0, 1), 154847911711546086932480),
  ((1, 1, 2, 1, 0), 25118663679273528197120),
  ((1, 1, 3, 0, 0), 31973961003021141155840),
  ((1, 2, 0, 0, 2), 117817179729567901368320),
  ((1, 2, 0, 1, 1), 23541930430500317429760),
  ((1, 2, 0, 2, 0), -6679027739562307747840),
  ((1, 2, 1, 0, 1), 224497582392190053171200),
  ((1, 2, 1, 1, 0), 24827057545948018769920),
  ((1, 2, 2, 0, 0), 83942467261841325936640),
  ((1, 3, 0, 0, 1), 96581782075978857758720),
  ((1, 3, 0, 1, 0), 11848506518406302269440),
  ((1, 3, 1, 0, 0), 75899262417637118648320),
  ((1, 4, 0, 0, 0), 23206829714131307673600),
  ((2, 0, 0, 0, 3), 31736004544923224965120),
  ((2, 0, 0, 1, 2), 28743595411115267850240),
  ((2, 0, 0, 2, 1), 80437780382680146247680),
  ((2, 0, 0, 3, 0), 139252673600681903390720),
  ((2, 0, 1, 0, 2), 85783807364161468989440),
  ((2, 0, 1, 1, 1), 61055990154261283471360),
  ((2, 0, 1, 2, 0), 117195903283665473372160),
  ((2, 0, 2, 0, 1), 80970542251716413440000),
  ((2, 0, 2, 1, 0), 42902242432679042088960),
  ((2, 0, 3, 0, 0), 20103781587948542566400),
  ((2, 1, 0, 0, 2), 108599892145379949445120),
  ((2, 1, 0, 1, 1), 21128161909821679861760),
  ((2, 1, 0, 2, 0), -3028943723686621347840),
  ((2, 1, 1, 0, 1), 221228685029951505530880),
  ((2, 1, 1, 1, 0), 28464599542506187653120),
  ((2, 1, 2, 0, 0), 86975905575002323230720),
  ((2, 2, 0, 0, 1), 147478853341193374351360),
  ((2, 2, 0, 1, 0), 20787623276239438479360),
  ((2, 2, 1, 0, 0), 126054928107644306350080),
  ((2, 3, 0, 0, 0), 53046952719545855467520),
  ((3, 0, 0, 0, 2), 32397283251590236405760),
  ((3, 0, 0, 1, 1), 13697358677347160555520),
  ((3, 0, 0, 2, 0), 19027826593329808670720),
  ((3, 0, 1, 0, 1), 69120951251911294648320),
  ((3, 0, 1, 1, 0), 19626803889626614333440),
  ((3, 0, 2, 0, 0), 30020352800555231068160),
  ((3, 1, 0, 0, 1), 91290388281736948285440),
  ((3, 1, 0, 1, 0), 12255264170813413130240),
  ((3, 1, 1, 0, 0), 84000248872936688353280),
  ((3, 2, 0, 0, 0), 55050124279020884705280),
  ((4, 0, 0, 0, 1), 20051417441706030366720),
  ((4, 0, 0, 1, 0), 3985258507555003432960),
  ((4, 0, 1, 0, 0), 19628865681596036956160),
  ((4, 1, 0, 0, 0), 25886308551212450365440),
  ((5, 0, 0, 0, 0), 4551517423280848732160)
]


private theorem polynomial49_degree : ∀ t ∈ polynomial49, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial50 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 622118718828318995251200),
  ((0, 0, 0, 2, 3), 1232144274573624456642560),
  ((0, 0, 0, 3, 2), 1250250142835178274652160),
  ((0, 0, 0, 4, 1), 1001126379689841487933440),
  ((0, 0, 0, 5, 0), 409320828118257519754240),
  ((0, 0, 1, 0, 4), 548685805130152917073920),
  ((0, 0, 1, 1, 3), 2102519507847396052172800),
  ((0, 0, 1, 2, 2), 2814634020578535651082240),
  ((0, 0, 1, 3, 1), 2792619727284037613813760),
  ((0, 0, 1, 4, 0), 1442793043606852364011520),
  ((0, 0, 2, 0, 3), 983860997766078998773760),
  ((0, 0, 2, 1, 2), 2350145552476989757194240),
  ((0, 0, 2, 2, 1), 3118950073124956934144000),
  ((0, 0, 2, 3, 0), 2103002396841466550312960),
  ((0, 0, 3, 0, 2), 679110998610249332817920),
  ((0, 0, 3, 1, 1), 1545411833753376619888640),
  ((0, 0, 3, 2, 0), 1499485357103112268431360),
  ((0, 0, 4, 0, 1), 290544199999032827248640),
  ((0, 0, 4, 1, 0), 526605628460635076608000),
  ((0, 0, 5, 0, 0), 74123232396822160769024),
  ((0, 1, 0, 0, 4), 450775253532598146170880),
  ((0, 1, 0, 1, 3), 1604921206472226129838080),
  ((0, 1, 0, 2, 2), 1534442508252246488186880),
  ((0, 1, 0, 3, 1), 1282750527941185245511680),
  ((0, 1, 0, 4, 0), 809631559758569945159680),
  ((0, 1, 1, 0, 3), 1879429456964037236490240),
  ((0, 1, 1, 1, 2), 3559475710112892629811200),
  ((0, 1, 1, 2, 1), 3280577588659137984266240),
  ((0, 1, 1, 3, 0), 2229899062875686118113280),
  ((0, 1, 2, 0, 2), 2101378620917362255462400),
  ((0, 1, 2, 1, 1), 3056047832094064976199680),
  ((0, 1, 2, 2, 0), 2237112014097703799767040),
  ((0, 1, 3, 0, 1), 1008328538856585215344640),
  ((0, 1, 3, 1, 0), 951385392452304593551360),
  ((0, 1, 4, 0, 0), 132167995400759470817280),
  ((0, 2, 0, 0, 3), 1107480649167859915161600),
  ((0, 2, 0, 1, 2), 2000198496144119990190080),
  ((0, 2, 0, 2, 1), 1262304024979258608353280),
  ((0, 2, 0, 3, 0), 664864323442934182010880),
  ((0, 2, 1, 0, 2), 2883216802319025715281920),
  ((0, 2, 1, 1, 1), 3648066492795236090511360),
  ((0, 2, 1, 2, 0), 1676573619190560921272320),
  ((0, 2, 2, 0, 1), 2459108799535745477509120),
  ((0, 2, 2, 1, 0), 1632785914912305576181760),
  ((0, 2, 3, 0, 0), 577239635288195514040320),
  ((0, 3, 0, 0, 2), 1254106821880563345653760),
  ((0, 3, 0, 1, 1), 1510151148242973225779200),
  ((0, 3, 0, 2, 0), 457416258433694344069120),
  ((0, 3, 1, 0, 1), 2226228525889416495104000),
  ((0, 3, 1, 1, 0), 1236082145168072003092480),
  ((0, 3, 2, 0, 0), 820422133747430711296000),
  ((0, 4, 0, 0, 1), 698498695160099020144640),
  ((0, 4, 0, 1, 0), 359962585234651527168000),
  ((0, 4, 1, 0, 0), 516760430147717512069120),
  ((0, 5, 0, 0, 0), 120899599853873029677056),
  ((1, 0, 0, 0, 4), 499730529331375531622400),
  ((1, 0, 0, 1, 3), 1876579726622860252282880),
  ((1, 0, 0, 2, 2), 2222592717050826468229120),
  ((1, 0, 0, 3, 1), 1878717343676233306275840),
  ((1, 0, 0, 4, 0), 868332333486264313344000),
  ((1, 0, 1, 0, 3), 1969294465174195939573760),
  ((1, 0, 1, 1, 2), 4346274571291374353121280),
  ((1, 0, 1, 2, 1), 4539554982306861573079040),
  ((1, 0, 1, 3, 0), 2434985060355168915456000),
  ((1, 0, 2, 0, 2), 2309920325348190094622720),
  ((1, 0, 2, 1, 1), 4131927978094809785303040),
  ((1, 0, 2, 2, 0), 2742654377730053886607360),
  ((1, 0, 3, 0, 1), 1263818561361415422607360),
  ((1, 0, 3, 1, 0), 1339856796505147921530880),
  ((1, 0, 4, 0, 0), 236160973051775652659200),
  ((1, 1, 0, 0, 3), 2092914116575976855961600),
  ((1, 1, 0, 1, 2), 4099735815154344586117120),
  ((1, 1, 0, 2, 1), 2901199137030923247288320),
  ((1, 1, 0, 3, 0), 1112815126548316547153920),
  ((1, 1, 1, 0, 2), 5672541057576337906073600),
  ((1, 1, 1, 1, 1), 7936184299036085801451520),
  ((1, 1, 1, 2, 0), 3132401214173971889192960),
  ((1, 1, 2, 0, 1), 4955133174769474781839360),
  ((1, 1, 2, 1, 0), 3088057571247298881126400),
  ((1, 1, 3, 0, 0), 1023166752096676516986880),
  ((1, 2, 0, 0, 2), 3770149751346172843786240),
  ((1, 2, 0, 1, 1), 5012596426534990251294720),
  ((1, 2, 0, 2, 0), 1344859760803555560816640),
  ((1, 2, 1, 0, 1), 7183922636550081701478400),
  ((1, 2, 1, 1, 0), 4040397516781749995438080),
  ((1, 2, 2, 0, 0), 2686158952378922429972480),
  ((1, 3, 0, 0, 1), 3090617026431323448279040),
  ((1, 3, 0, 1, 0), 1674813205998904527421440),
  ((1, 3, 1, 0, 0), 2428776397364387796746240),
  ((1, 4, 0, 0, 0), 742618550852201845555200),
  ((2, 0, 0, 0, 3), 1015552145437543198883840),
  ((2, 0, 0, 1, 2), 2197495800903923476725760),
  ((2, 0, 0, 2, 1), 1992358365069561603686400),
  ((2, 0, 0, 3, 0), 840233223491122303959040),
  ((2, 0, 1, 0, 2), 2745081835653167007662080),
  ((2, 0, 1, 1, 1), 4516554802947404624035840),
  ((2, 0, 1, 2, 0), 2173723447470527739002880),
  ((2, 0, 2, 0, 1), 2591057352054925230080000),
  ((2, 0, 2, 1, 0), 2078050368122901845114880),
  ((2, 0, 3, 0, 0), 643321010814353362124800),
  ((2, 1, 0, 0, 2), 3475196548652158382243840),
  ((2, 1, 0, 1, 1), 5057373897475334857031680),
  ((2, 1, 0, 2, 0), 1581497287899438576107520),
  ((2, 1, 1, 0, 1), 7079317920958448176988160),
  ((2, 1, 1, 1, 0), 4489191292124716805652480),
  ((2, 1, 2, 0, 0), 2783228978400074343383040),
  ((2, 2, 0, 0, 1), 4719323306918187979243520),
  ((2, 2, 0, 1, 0), 2878855702958032078110720),
  ((2, 2, 1, 0, 0), 4033757699444617803202560),
  ((2, 3, 0, 0, 0), 1697502487025467374960640),
  ((3, 0, 0, 0, 2), 1036713064050887564984320),
  ((3, 0, 0, 1, 1), 1679803951345345741455360),
  ((3, 0, 0, 2, 0), 690665720345312852049920),
  ((3, 0, 1, 0, 1), 2211870440061161428746240),
  ((3, 0, 1, 1, 0), 1658032844201012842987520),
  ((3, 0, 2, 0, 0), 960651289617767394181120),
  ((3, 1, 0, 0, 1), 2921292425015582345134080),
  ((3, 1, 0, 1, 0), 1957688203661682920652800),
  ((3, 1, 1, 0, 0), 2688007963933974027304960),
  ((3, 2, 0, 0, 0), 1761603976928668310568960),
  ((4, 0, 0, 0, 1), 641645358134592971735040),
  ((4, 0, 0, 1, 0), 477945072940279260774400),
  ((4, 0, 1, 0, 0), 628123701811073182597120),
  ((4, 1, 0, 0, 0), 828361873638798411694080),
  ((5, 0, 0, 0, 0), 145648557544987159429120)
]


private theorem polynomial50_degree : ∀ t ∈ polynomial50, degree t.1 = 5 := by decide +kernel

private theorem polynomial50_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial50 x :=
  eval_nonnegative polynomial50 (by decide +kernel) x hx


private noncomputable def polynomial51 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 793462184124039844331520),
  ((0, 0, 0, 2, 3), 2826215334517905482055680),
  ((0, 0, 0, 3, 2), 6610521280080116879196160),
  ((0, 0, 0, 4, 1), 8483430350099168844840960),
  ((0, 0, 0, 5, 0), 4232436668071247614050304),
  ((0, 0, 1, 0, 4), 548685805130152917073920),
  ((0, 0, 1, 1, 3), 2325609558730754867855360),
  ((0, 0, 1, 2, 2), 7022801464407383059988480),
  ((0, 0, 1, 3, 1), 14288551923336804659363840),
  ((0, 0, 1, 4, 0), 9996386811277966070251520),
  ((0, 0, 2, 0, 3), 983860997766078998773760),
  ((0, 0, 2, 1, 2), 2598912484036617258926080),
  ((0, 0, 2, 2, 1), 8822813427847443261685760),
  ((0, 0, 2, 3, 0), 10320720814418097644503040),
  ((0, 0, 3, 0, 2), 679110998610249332817920),
  ((0, 0, 3, 1, 1), 2082495128650168024432640),
  ((0, 0, 3, 2, 0), 4672410278796035400663040),
  ((0, 0, 4, 0, 1), 290544199999032827248640),
  ((0, 0, 4, 1, 0), 921043261520510682398720),
  ((0, 0, 5, 0, 0), 74123232396822160769024),
  ((0, 1, 0, 0, 4), 622118718828318995251200),
  ((0, 1, 0, 1, 3), 3323655891822271696732160),
  ((0, 1, 0, 2, 2), 10865430177157273333268480),
  ((0, 1, 0, 3, 1), 20182102766454765875363840),
  ((0, 1, 0, 4, 0), 13346125770001447670251520),
  ((0, 1, 1, 0, 3), 2102519507847396052172800),
  ((0, 1, 1, 1, 2), 7699060372201249974517760),
  ((0, 1, 1, 2, 1), 24037192865567135519211520),
  ((0, 1, 1, 3, 0), 24880800972505213913006080),
  ((0, 1, 2, 0, 2), 2350145552476989757194240),
  ((0, 1, 2, 1, 1), 9419752460405762760376320),
  ((0, 1, 2, 2, 0), 17920366620619088980869120),
  ((0, 1, 3, 0, 1), 1545411833753376619888640),
  ((0, 1, 3, 1, 0), 5046556035960144480174080),
  ((0, 1, 4, 0, 0), 526605628460635076608000),
  ((0, 2, 0, 0, 3), 1232144274573624456642560),
  ((0, 2, 0, 1, 2), 5967058348758823159726080),
  ((0, 2, 0, 2, 1), 17592833969888342845685760),
  ((0, 2, 0, 3, 0), 16846278497478833644503040),
  ((0, 2, 1, 0, 2), 2814634020578535651082240),
  ((0, 2, 1, 1, 1), 13475140775045087698616320),
  ((0, 2, 1, 2, 0), 22924212288500900948869120),
  ((0, 2, 2, 0, 1), 3118950073124956934144000),
  ((0, 2, 2, 1, 0), 10380902366951095502110720),
  ((0, 2, 3, 0, 0), 1499485357103112268431360),
  ((0, 3, 0, 0, 2), 1250250142835178274652160),
  ((0, 3, 0, 1, 1), 6726260509577546657955840),
  ((0, 3, 0, 2, 0), 10560644970104675410903040),
  ((0, 3, 1, 0, 1), 2792619727284037613813760),
  ((0, 3, 1, 1, 0), 9312445285979132793978880),
  ((0, 3, 2, 0, 0), 2103002396841466550312960),
  ((0, 4, 0, 0, 1), 1001126379689841487933440),
  ((0, 4, 0, 1, 0), 3283576721424005252382720),
  ((0, 4, 1, 0, 0), 1442793043606852364011520),
  ((0, 5, 0, 0, 0), 409320828118257519754240),
  ((1, 0, 0, 0, 4), 499730529331375531622400),
  ((1, 0, 0, 1, 3), 1660245336669743648604160),
  ((1, 0, 0, 2, 2), 4461048989240789544468480),
  ((1, 0, 0, 3, 1), 10359518027924830515363840),
  ((1, 0, 0, 4, 0), 7763227505462311670251520),
  ((1, 0, 1, 0, 3), 1969294465174195939573760),
  ((1, 0, 1, 1, 2), 3020008085006410800168960),
  ((1, 0, 1, 2, 1), 9469773967705356390891520),
  ((1, 0, 1, 3, 0), 12602294262344575961006080),
  ((1, 0, 2, 0, 2), 2309920325348190094622720),
  ((1, 0, 2, 1, 1), 3308722781420144788766720),
  ((1, 0, 2, 2, 0), 7480661320804540214149120),
  ((1, 0, 3, 0, 1), 1263818561361415422607360),
  ((1, 0, 3, 1, 0), 1656546840913619326074880),
  ((1, 0, 4, 0, 0), 236160973051775652659200),
  ((1, 1, 0, 0, 3), 1876579726622860252282880),
  ((1, 1, 0, 1, 2), 4790635053048961286799360),
  ((1, 1, 0, 2, 1), 15952408002526096937451520),
  ((1, 1, 0, 3, 0), 18137478990195977177006080),
  ((1, 1, 1, 0, 2), 4346274571291374353121280),
  ((1, 1, 1, 1, 1), 10222035630191360490864640),
  ((1, 1, 1, 2, 0), 20730613384347889424138240),
  ((1, 1, 2, 0, 1), 4131927978094809785303040),
  ((1, 1, 2, 1, 0), 7882559939672916665303040),
  ((1, 1, 3, 0, 0), 1339856796505147921530880),
  ((1, 2, 0, 0, 2), 2222592717050826468229120),
  ((1, 2, 0, 1, 1), 8371104925026476590366720),
  ((1, 2, 0, 2, 0), 15507945005183999798149120),
  ((1, 2, 1, 0, 1), 4539554982306861573079040),
  ((1, 2, 1, 1, 0), 11477509147957041603543040),
  ((1, 2, 2, 0, 0), 2742654377730053886607360),
  ((1, 3, 0, 0, 1), 1878717343676233306275840),
  ((1, 3, 0, 1, 0), 5833843541341797959598080),
  ((1, 3, 1, 0, 0), 2434985060355168915456000),
  ((1, 4, 0, 0, 0), 868332333486264313344000),
  ((2, 0, 0, 0, 3), 1015552145437543198883840),
  ((2, 0, 0, 1, 2), 919795053155688571207680),
  ((2, 0, 0, 2, 1), 2574008972245764679925760),
  ((2, 0, 0, 3, 0), 4456085555221820908503040),
  ((2, 0, 1, 0, 2), 2745081835653167007662080),
  ((2, 0, 1, 1, 1), 1953791684936361071083520),
  ((2, 0, 1, 2, 0), 3750268905077295147909120),
  ((2, 0, 2, 0, 1), 2591057352054925230080000),
  ((2, 0, 2, 1, 0), 1372871757845729346846720),
  ((2, 0, 3, 0, 0), 643321010814353362124800),
  ((2, 1, 0, 0, 2), 2197495800903923476725760),
  ((2, 1, 0, 1, 1), 2912059562802911557713920),
  ((2, 1, 0, 2, 0), 6635665233253745421189120),
  ((2, 1, 1, 0, 1), 4516554802947404624035840),
  ((2, 1, 1, 1, 0), 4205702497757394150359040),
  ((2, 1, 2, 0, 0), 2078050368122901845114880),
  ((2, 2, 0, 0, 1), 1992358365069561603686400),
  ((2, 2, 0, 1, 0), 3459902053047295247646720),
  ((2, 2, 1, 0, 0), 2173723447470527739002880),
  ((2, 3, 0, 0, 0), 840233223491122303959040),
  ((3, 0, 0, 0, 2), 1036713064050887564984320),
  ((3, 0, 0, 1, 1), 438315477675109137776640),
  ((3, 0, 0, 2, 0), 608890450986553877463040),
  ((3, 0, 1, 0, 1), 2211870440061161428746240),
  ((3, 0, 1, 1, 0), 628057724468051658670080),
  ((3, 0, 2, 0, 0), 960651289617767394181120),
  ((3, 1, 0, 0, 1), 1679803951345345741455360),
  ((3, 1, 0, 1, 0), 804974677719568487546880),
  ((3, 1, 1, 0, 0), 1658032844201012842987520),
  ((3, 2, 0, 0, 0), 690665720345312852049920),
  ((4, 0, 0, 0, 1), 641645358134592971735040),
  ((4, 0, 0, 1, 0), 127528272241760109854720),
  ((4, 0, 1, 0, 0), 628123701811073182597120),
  ((4, 1, 0, 0, 0), 477945072940279260774400),
  ((5, 0, 0, 0, 0), 145648557544987159429120)
]


private theorem polynomial51_degree : ∀ t ∈ polynomial51, degree t.1 = 5 := by decide +kernel

private theorem polynomial51_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial51 x :=
  eval_nonnegative polynomial51 (by decide +kernel) x hx


private theorem polynomial49_split_1_3 (x : Point) :
    eval (splitRaw 1 3 polynomial49) x = eval polynomial50 x :=
  eval_eq_of_pack (splitRaw 1 3 polynomial49) polynomial50
    (splitRaw_homogeneous polynomial49 1 3 (by decide) polynomial49_degree)
    polynomial50_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial49_split_3_1 (x : Point) :
    eval (splitRaw 3 1 polynomial49) x = eval polynomial51 x :=
  eval_eq_of_pack (splitRaw 3 1 polynomial49) polynomial51
    (splitRaw_homogeneous polynomial49 3 1 (by decide) polynomial49_degree)
    polynomial51_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial49_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial49 x := by
  exact splitRaw_nonnegative 1 3 (by decide) polynomial49
    (summed_exponents_le_five polynomial49_degree (by decide))
    (summed_exponents_le_five polynomial49_degree (by decide))
    (fun z hz => (polynomial49_split_1_3 z).symm ▸ polynomial50_nonnegative z hz)
    (fun z hz => (polynomial49_split_3_1 z).symm ▸ polynomial51_nonnegative z hz) x hx


private noncomputable def polynomial52 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 24795693253876245135360),
  ((0, 0, 0, 2, 3), 88319229203684546314240),
  ((0, 0, 0, 3, 2), 206578790002503652474880),
  ((0, 0, 0, 4, 1), 265107198440599026401280),
  ((0, 0, 0, 5, 0), 132263645877226487939072),
  ((0, 0, 1, 0, 4), 18676283779029071953920),
  ((0, 0, 1, 1, 3), 93467930649742690222080),
  ((0, 0, 1, 2, 2), 299517310611686767984640),
  ((0, 0, 1, 3, 1), 569299556835899337605120),
  ((0, 0, 1, 4, 0), 382173316159175639695360),
  ((0, 0, 2, 0, 3), 31637725192295853588480),
  ((0, 0, 2, 1, 2), 164857150602791750205440),
  ((0, 0, 2, 2, 1), 591428585882025779527680),
  ((0, 0, 2, 3, 0), 641699384006408111390720),
  ((0, 0, 3, 0, 2), 20208040460771272949760),
  ((0, 0, 3, 1, 1), 215448056116199313899520),
  ((0, 0, 3, 2, 0), 448383884572442461470720),
  ((0, 0, 4, 0, 1), 35009143603911652802560),
  ((0, 0, 4, 1, 0), 182725540990868452802560),
  ((0, 0, 5, 0, 0), 31497801312212975878144),
  ((0, 1, 0, 0, 4), 14086726672893692067840),
  ((0, 1, 0, 1, 3), 31090034831522888417280),
  ((0, 1, 0, 2, 2), 59353016064818625904640),
  ((0, 1, 0, 3, 1), 200952629141026761605120),
  ((0, 1, 0, 4, 0), 172814631238958039695360),
  ((0, 1, 1, 0, 3), 52060774917253050531840),
  ((0, 1, 1, 1, 2), 63933234486222630420480),
  ((0, 1, 1, 2, 1), 299724937530312868495360),
  ((0, 1, 1, 3, 0), 447814420039200606781440),
  ((0, 1, 2, 0, 2), 16738403661529112248320),
  ((0, 1, 2, 1, 1), 76330212238651042037760),
  ((0, 1, 2, 2, 0), 378395907170420821852160),
  ((0, 1, 3, 0, 1), -16142530353871981117440),
  ((0, 1, 3, 1, 0), 131272158779159389143040),
  ((0, 1, 4, 0, 0), 16081742781558972743680),
  ((0, 2, 0, 0, 3), 34608770286495622348800),
  ((0, 2, 0, 1, 2), 7439891457704685731840),
  ((0, 2, 0, 2, 1), 5603168169368412487680),
  ((0, 2, 0, 3, 0), 91889828456757167390720),
  ((0, 2, 1, 0, 2), 62383870415371205836800),
  ((0, 2, 1, 1, 1), 15048532564638601052160),
  ((0, 2, 1, 2, 0), 156076789404569603932160),
  ((0, 2, 2, 0, 1), 5872288498781452697600),
  ((0, 2, 2, 1, 0), 71671686757133278248960),
  ((0, 2, 3, 0, 0), 5599771710951302758400),
  ((0, 3, 0, 0, 2), 39190838183767604551680),
  ((0, 3, 0, 1, 1), 7072109870173449093120),
  ((0, 3, 0, 2, 0), 4967510949884232990720),
  ((0, 3, 1, 0, 1), 42557500792109673185280),
  ((0, 3, 1, 1, 0), 13471654090673320099840),
  ((0, 3, 2, 0, 0), 3801194602700457082880),
  ((0, 4, 0, 0, 1), 21828084223753094379520),
  ((0, 4, 0, 1, 0), 3607099099998059560960),
  ((0, 4, 1, 0, 0), 9090697170101036830720),
  ((0, 5, 0, 0, 0), 3778112495433532177408),
  ((1, 0, 0, 0, 4), 17146431410317278658560),
  ((1, 0, 0, 1, 3), 72675298710336089620480),
  ((1, 0, 0, 2, 2), 219462545762730720624640),
  ((1, 0, 0, 3, 1), 446517247604275145605120),
  ((1, 0, 0, 4, 0), 312387087852436439695360),
  ((1, 0, 1, 0, 3), 61442172684066251735040),
  ((1, 0, 1, 1, 2), 230488807848126819860480),
  ((1, 0, 1, 2, 1), 806921241990138020495360),
  ((1, 0, 1, 3, 0), 896268406103994206781440),
  ((1, 0, 2, 0, 2), 51710391174481206968320),
  ((1, 0, 2, 1, 1), 428401315720556194037760),
  ((1, 0, 2, 2, 0), 934267092731611221852160),
  ((1, 0, 3, 0, 1), 71373457243456402882560),
  ((1, 0, 3, 1, 0), 451820362018992989143040),
  ((1, 0, 4, 0, 0), 89939941475037372743680),
  ((1, 1, 0, 0, 3), 58732170530126163640320),
  ((1, 1, 0, 1, 2), 42266181737116682158080),
  ((1, 1, 0, 2, 1), 162772811285120533135360),
  ((1, 1, 0, 3, 0), 305501709371830110781440),
  ((1, 1, 1, 0, 2), 85405419565409722368000),
  ((1, 1, 1, 1, 1), 102218404234204618424320),
  ((1, 1, 1, 2, 0), 495623100321046535864320),
  ((1, 1, 2, 0, 1), -20039759745013386444800),
  ((1, 1, 2, 1, 0), 208599262698493884497920),
  ((1, 1, 3, 0, 0), 12383836791578381516800),
  ((1, 2, 0, 0, 2), 90100525072469553602560),
  ((1, 2, 0, 1, 1), 19295231497569459240960),
  ((1, 2, 0, 2, 0), 74698880832503648092160),
  ((1, 2, 1, 0, 1), 82891017549778131517440),
  ((1, 2, 1, 1, 0), 75711121026841858539520),
  ((1, 2, 2, 0, 0), 6749922293352320368640),
  ((1, 3, 0, 0, 1), 69569641434044265472000),
  ((1, 3, 0, 1, 0), 12660080304539811184640),
  ((1, 3, 1, 0, 0), 26653504300791720263680),
  ((1, 4, 0, 0, 0), 16148763442116172252160),
  ((2, 0, 0, 0, 3), 30745656180189968711680),
  ((2, 0, 0, 1, 2), 81216015126144289341440),
  ((2, 0, 0, 2, 1), 275712919620232601927680),
  ((2, 0, 0, 3, 0), 322522525450565551390720),
  ((2, 0, 1, 0, 2), 55148302072290809446400),
  ((2, 0, 1, 1, 1), 287070249702526979932160),
  ((2, 0, 1, 2, 0), 642306260999114755932160),
  ((2, 0, 2, 0, 1), 61912711995725642137600),
  ((2, 0, 2, 1, 0), 423082155901758430248960),
  ((2, 0, 3, 0, 0), 98789687930359686758400),
  ((2, 1, 0, 0, 2), 65668081903667570483200),
  ((2, 1, 0, 1, 1), 37308689534894968668160),
  ((2, 1, 0, 2, 0), 152455337436996407132160),
  ((2, 1, 1, 0, 1), 34213689324063640944640),
  ((2, 1, 1, 1, 0), 115185995257267376619520),
  ((2, 1, 2, 0, 0), -5741863892554920591360),
  ((2, 2, 0, 0, 1), 76847149985492046172160),
  ((2, 2, 0, 1, 0), 25134544643197469327360),
  ((2, 2, 1, 0, 0), 24289964354695332945920),
  ((2, 3, 0, 0, 0), 25638191679607209728000),
  ((3, 0, 0, 0, 2), 21222218706570291650560),
  ((3, 0, 0, 1, 1), 65077972770317750763520),
  ((3, 0, 0, 2, 0), 146012821212376106270720),
  ((3, 0, 1, 0, 1), 33141719957213974855680),
  ((3, 0, 1, 1, 0), 178493726601577066659840),
  ((3, 0, 2, 0, 0), 53717578821032330362880),
  ((3, 1, 0, 0, 1), 31510266839268287979520),
  ((3, 1, 0, 1, 0), 23384109822756817469440),
  ((3, 1, 1, 0, 0), 1068037847168726548480),
  ((3, 2, 0, 0, 0), 18038738602756109813760),
  ((4, 0, 0, 0, 1), 9079506249969775851520),
  ((4, 0, 0, 1, 0), 28782601922515958824960),
  ((4, 0, 1, 0, 0), 15783479716138936094720),
  ((4, 1, 0, 0, 0), 4130249856273733463040),
  ((5, 0, 0, 0, 0), 2316351012400692524032)
]


private theorem polynomial52_degree : ∀ t ∈ polynomial52, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial53 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 793462184124039844331520),
  ((0, 0, 0, 2, 3), 2826215334517905482055680),
  ((0, 0, 0, 3, 2), 6610521280080116879196160),
  ((0, 0, 0, 4, 1), 8483430350099168844840960),
  ((0, 0, 0, 5, 0), 4232436668071247614050304),
  ((0, 0, 1, 0, 4), 524208167230764224348160),
  ((0, 0, 1, 1, 3), 1992927447700249258229760),
  ((0, 0, 1, 2, 2), 5741925226824086302228480),
  ((0, 0, 1, 3, 1), 12324034975630817587363840),
  ((0, 0, 1, 4, 0), 8879807158370138870251520),
  ((0, 0, 2, 0, 3), 946458163168356211752960),
  ((0, 0, 2, 1, 2), 1889842212373752530862080),
  ((0, 0, 2, 2, 1), 7174053532653656484085760),
  ((0, 0, 2, 3, 0), 9451229060018927084503040),
  ((0, 0, 3, 0, 2), 554084610885756782346240),
  ((0, 0, 3, 1, 1), 1255595643158649624330240),
  ((0, 0, 3, 2, 0), 3951296368389268480983040),
  ((0, 0, 4, 0, 1), 178248973529367783895040),
  ((0, 0, 4, 1, 0), 805496279435664999710720),
  ((0, 0, 5, 0, 0), 69849320072958277471232),
  ((0, 1, 0, 0, 4), 450775253532598146170880),
  ((0, 1, 0, 1, 3), 994881114608732429352960),
  ((0, 1, 0, 2, 2), 1899296514074196028948480),
  ((0, 1, 0, 3, 1), 6430484132512856371363840),
  ((0, 1, 0, 4, 0), 5530068199646657270251520),
  ((0, 1, 1, 0, 3), 1940453047843908723671040),
  ((0, 1, 1, 1, 2), 1261008278426112030146560),
  ((0, 1, 1, 2, 1), 4974900381904795095531520),
  ((0, 1, 1, 3, 0), 10105505231243439065006080),
  ((0, 1, 2, 0, 2), 2072629272348594700615680),
  ((0, 1, 2, 1, 1), 1021148855827588731371520),
  ((0, 1, 2, 2, 0), 5643616150633701829509120),
  ((0, 1, 3, 0, 1), 842347543660129285406720),
  ((0, 1, 3, 1, 0), 1317835563861752576737280),
  ((0, 1, 4, 0, 0), 187876442338269515438080),
  ((0, 2, 0, 0, 3), 1107480649167859915161600),
  ((0, 2, 0, 1, 2), 238076526646549943418880),
  ((0, 2, 0, 2, 1), 179301381419789199605760),
  ((0, 2, 0, 3, 0), 2940474510616229356503040),
  ((0, 2, 1, 0, 2), 2879302159466784311869440),
  ((0, 2, 1, 1, 1), 580237794802543173304320),
  ((0, 2, 1, 2, 0), 2735669156067556846469120),
  ((0, 2, 2, 0, 1), 2116106369741032308244480),
  ((0, 2, 2, 1, 0), 1069833949033132767313920),
  ((0, 2, 3, 0, 0), 437314653975976867061760),
  ((0, 3, 0, 0, 2), 1254106821880563345653760),
  ((0, 3, 0, 1, 1), 226307515845550370979840),
  ((0, 3, 0, 2, 0), 158960350396295455703040),
  ((0, 3, 1, 0, 1), 2077917402993952811253760),
  ((0, 3, 1, 1, 0), 446400807850648933498880),
  ((0, 3, 2, 0, 0), 623560865899519409438720),
  ((0, 4, 0, 0, 1), 698498695160099020144640),
  ((0, 4, 0, 1, 0), 115427171199937905950720),
  ((0, 4, 1, 0, 0), 447700154356299163484160),
  ((0, 5, 0, 0, 0), 120899599853873029677056),
  ((1, 0, 0, 0, 4), 548685805130152917073920),
  ((1, 0, 0, 1, 3), 2325609558730754867855360),
  ((1, 0, 0, 2, 2), 7022801464407383059988480),
  ((1, 0, 0, 3, 1), 14288551923336804659363840),
  ((1, 0, 0, 4, 0), 9996386811277966070251520),
  ((1, 0, 1, 0, 3), 1922789491427078646005760),
  ((1, 0, 1, 1, 2), 4364079833363896032296960),
  ((1, 0, 1, 2, 1), 15515104852404136858091520),
  ((1, 0, 1, 3, 0), 19228321847613189081006080),
  ((1, 0, 2, 0, 2), 1817730686498883863511040),
  ((1, 0, 2, 1, 1), 4399319611618642173624320),
  ((1, 0, 2, 2, 0), 12036712591081291246469120),
  ((1, 0, 3, 0, 1), 815177425929061653708800),
  ((1, 0, 3, 1, 0), 2995163304195474173460480),
  ((1, 0, 4, 0, 0), 303751936605751934289920),
  ((1, 1, 0, 0, 3), 1879429456964037236490240),
  ((1, 1, 0, 1, 2), 1352517815587733829058560),
  ((1, 1, 0, 2, 1), 5208729961123857060331520),
  ((1, 1, 0, 3, 0), 9776054699898563545006080),
  ((1, 1, 1, 0, 2), 4249703515365581273169920),
  ((1, 1, 1, 1, 1), 2252941875669496590499840),
  ((1, 1, 1, 2, 0), 10320333791776861312778240),
  ((1, 1, 2, 0, 1), 2835609597253405384048640),
  ((1, 1, 2, 1, 0), 3184013965326376281047040),
  ((1, 1, 3, 0, 0), 681756992196491488215040),
  ((1, 2, 0, 0, 2), 2883216802319025715281920),
  ((1, 2, 0, 1, 1), 617447407922222695710720),
  ((1, 2, 0, 2, 0), 2390364186640116738949120),
  ((1, 2, 1, 0, 1), 4665599069630574846935040),
  ((1, 2, 1, 1, 0), 1819061791047380673495040),
  ((1, 2, 2, 0, 0), 1468824126787396117381120),
  ((1, 3, 0, 0, 1), 2226228525889416495104000),
  ((1, 3, 0, 1, 0), 405122569745273957908480),
  ((1, 3, 1, 0, 0), 1459976929108102548357120),
  ((1, 4, 0, 0, 0), 516760430147717512069120),
  ((2, 0, 0, 0, 3), 983860997766078998773760),
  ((2, 0, 0, 1, 2), 2598912484036617258926080),
  ((2, 0, 0, 2, 1), 8822813427847443261685760),
  ((2, 0, 0, 3, 0), 10320720814418097644503040),
  ((2, 0, 1, 0, 2), 1933062143615334078873600),
  ((2, 0, 1, 1, 1), 5190063027798751177605120),
  ((2, 0, 1, 2, 0), 12716185574977778609029120),
  ((2, 0, 2, 0, 1), 1383788410442250634035200),
  ((2, 0, 2, 1, 0), 4507221566417786209566720),
  ((2, 0, 3, 0, 0), 571903920288429235363840),
  ((2, 1, 0, 0, 2), 2101378620917362255462400),
  ((2, 1, 0, 1, 1), 1193878065116638997381120),
  ((2, 1, 0, 2, 0), 4878570797983885028229120),
  ((2, 1, 1, 0, 1), 3006527828720763732623360),
  ((2, 1, 1, 1, 0), 2647281352698597044387840),
  ((2, 1, 2, 0, 0), 958021118845258995875840),
  ((2, 2, 0, 0, 1), 2459108799535745477509120),
  ((2, 2, 0, 1, 0), 804305428582319018475520),
  ((2, 2, 1, 0, 0), 1619272630296271394078720),
  ((2, 3, 0, 0, 0), 820422133747430711296000),
  ((3, 0, 0, 0, 2), 679110998610249332817920),
  ((3, 0, 0, 1, 1), 2082495128650168024432640),
  ((3, 0, 0, 2, 0), 4672410278796035400663040),
  ((3, 0, 1, 0, 1), 1034431788743716205363200),
  ((3, 0, 1, 1, 0), 3230045382789342146068480),
  ((3, 0, 2, 0, 0), 582594842167657333800960),
  ((3, 1, 0, 0, 1), 1008328538856585215344640),
  ((3, 1, 0, 1, 0), 748291514328218159022080),
  ((3, 1, 1, 0, 0), 594328240842895138816000),
  ((3, 2, 0, 0, 0), 577239635288195514040320),
  ((4, 0, 0, 0, 1), 290544199999032827248640),
  ((4, 0, 0, 1, 0), 921043261520510682398720),
  ((4, 0, 1, 0, 0), 318619673158602712924160),
  ((4, 1, 0, 0, 0), 132167995400759470817280),
  ((5, 0, 0, 0, 0), 74123232396822160769024)
]


private theorem polynomial53_degree : ∀ t ∈ polynomial53, degree t.1 = 5 := by decide +kernel

private theorem polynomial53_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial53 x :=
  eval_nonnegative polynomial53 (by decide +kernel) x hx


private noncomputable def polynomial54 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 793462184124039844331520),
  ((0, 0, 0, 2, 3), 2826215334517905482055680),
  ((0, 0, 0, 3, 2), 6610521280080116879196160),
  ((0, 0, 0, 4, 1), 8483430350099168844840960),
  ((0, 0, 0, 5, 0), 4232436668071247614050304),
  ((0, 0, 1, 0, 4), 597641080928930302525440),
  ((0, 0, 1, 1, 3), 2990973780791766087106560),
  ((0, 0, 1, 2, 2), 9584553939573976575508480),
  ((0, 0, 1, 3, 1), 18217585818748778803363840),
  ((0, 0, 1, 4, 0), 12229546117093620470251520),
  ((0, 0, 2, 0, 3), 1012407206153467314831360),
  ((0, 0, 2, 1, 2), 5275428819289336006574080),
  ((0, 0, 2, 2, 1), 18925714748224824944885760),
  ((0, 0, 2, 3, 0), 20534380288205059564503040),
  ((0, 0, 3, 0, 2), 646657294744680734392320),
  ((0, 0, 3, 1, 1), 6894337795718378044784640),
  ((0, 0, 3, 2, 0), 14348284306318158767063040),
  ((0, 0, 4, 0, 1), 1120292595325172889681920),
  ((0, 0, 4, 1, 0), 5847217311707790489681920),
  ((0, 0, 5, 0, 0), 1007929641990815228100608),
  ((0, 1, 0, 0, 4), 524208167230764224348160),
  ((0, 1, 0, 1, 3), 1992927447700249258229760),
  ((0, 1, 0, 2, 2), 5741925226824086302228480),
  ((0, 1, 0, 3, 1), 12324034975630817587363840),
  ((0, 1, 0, 4, 0), 8879807158370138870251520),
  ((0, 1, 1, 0, 3), 1845379604829516123340800),
  ((0, 1, 1, 1, 2), 6298360571068898093301760),
  ((0, 1, 1, 2, 1), 23721313748709830840811520),
  ((0, 1, 1, 3, 0), 27699411008832269273006080),
  ((0, 1, 2, 0, 2), 1237800400701486897561600),
  ((0, 1, 2, 1, 1), 11562790089395983739781120),
  ((0, 1, 2, 2, 0), 27576760974203971300229120),
  ((0, 1, 3, 0, 1), 1982304704988394081484800),
  ((0, 1, 3, 1, 0), 13794789163882131205652480),
  ((0, 1, 4, 0, 0), 2777131989481981634150400),
  ((0, 2, 0, 0, 3), 946458163168356211752960),
  ((0, 2, 0, 1, 2), 1889842212373752530862080),
  ((0, 2, 0, 2, 1), 7174053532653656484085760),
  ((0, 2, 0, 3, 0), 9451229060018927084503040),
  ((0, 2, 1, 0, 2), 1251878392965945993461760),
  ((0, 2, 1, 1, 1), 6512425003124309014609920),
  ((0, 2, 1, 2, 0), 18064162059701909056389120),
  ((0, 2, 2, 0, 1), 1339996472485083409285120),
  ((0, 2, 2, 1, 0), 12494731272318577299947520),
  ((0, 2, 3, 0, 0), 3079238047674535620116480),
  ((0, 3, 0, 0, 2), 554084610885756782346240),
  ((0, 3, 0, 1, 1), 1255595643158649624330240),
  ((0, 3, 0, 2, 0), 3951296368389268480983040),
  ((0, 3, 1, 0, 1), 583644244574812985753600),
  ((0, 3, 1, 1, 0), 5126134671623567420948480),
  ((0, 3, 2, 0, 0), 1728275918188151842406400),
  ((0, 4, 0, 0, 1), 178248973529367783895040),
  ((0, 4, 0, 1, 0), 805496279435664999710720),
  ((0, 4, 1, 0, 0), 510616758391313259274240),
  ((0, 5, 0, 0, 0), 69849320072958277471232),
  ((1, 0, 0, 0, 4), 548685805130152917073920),
  ((1, 0, 0, 1, 3), 2325609558730754867855360),
  ((1, 0, 0, 2, 2), 7022801464407383059988480),
  ((1, 0, 0, 3, 1), 14288551923336804659363840),
  ((1, 0, 0, 4, 0), 9996386811277966070251520),
  ((1, 0, 1, 0, 3), 1966149525890120055521280),
  ((1, 0, 1, 1, 2), 7375641851140058235535360),
  ((1, 0, 1, 2, 1), 25821479743684416655851520),
  ((1, 0, 1, 3, 0), 28680588995327814617006080),
  ((1, 0, 2, 0, 2), 1654732517583398622986240),
  ((1, 0, 2, 1, 1), 13708842103057798209208320),
  ((1, 0, 2, 2, 0), 29896546967411559099269120),
  ((1, 0, 3, 0, 1), 2283950631790604892241920),
  ((1, 0, 3, 1, 0), 14458251584607775652577280),
  ((1, 0, 4, 0, 0), 2878078127201195927797760),
  ((1, 1, 0, 0, 3), 1922789491427078646005760),
  ((1, 1, 0, 1, 2), 4364079833363896032296960),
  ((1, 1, 0, 2, 1), 15515104852404136858091520),
  ((1, 1, 0, 3, 0), 19228321847613189081006080),
  ((1, 1, 1, 0, 2), 3021219230629954180874240),
  ((1, 1, 1, 1, 1), 15344336570805072103997440),
  ((1, 1, 1, 2, 0), 37826516572548303673098240),
  ((1, 1, 2, 0, 1), 3105289791765693155246080),
  ((1, 1, 2, 1, 0), 25024965580087565630832640),
  ((1, 1, 3, 0, 0), 5954297643067645959864320),
  ((1, 2, 0, 0, 2), 1817730686498883863511040),
  ((1, 2, 0, 1, 1), 4399319611618642173624320),
  ((1, 2, 0, 2, 0), 12036712591081291246469120),
  ((1, 2, 1, 0, 1), 2055454958320964538204160),
  ((1, 2, 1, 1, 0), 14786965859846468759715840),
  ((1, 2, 2, 0, 0), 4668328652146493611048960),
  ((1, 3, 0, 0, 1), 815177425929061653708800),
  ((1, 3, 0, 1, 0), 2995163304195474173460480),
  ((1, 3, 1, 0, 0), 1748258500649523986104320),
  ((1, 4, 0, 0, 0), 303751936605751934289920),
  ((2, 0, 0, 0, 3), 983860997766078998773760),
  ((2, 0, 0, 1, 2), 2598912484036617258926080),
  ((2, 0, 0, 2, 1), 8822813427847443261685760),
  ((2, 0, 0, 3, 0), 10320720814418097644503040),
  ((2, 0, 1, 0, 2), 1764745666313305902284800),
  ((2, 0, 1, 1, 1), 9186247990480863357829120),
  ((2, 0, 1, 2, 0), 20553800351971672189829120),
  ((2, 0, 2, 0, 1), 1981206783863220548403200),
  ((2, 0, 2, 1, 0), 13538628988856269767966720),
  ((2, 0, 3, 0, 0), 3161270013771509976268800),
  ((2, 1, 0, 0, 2), 1933062143615334078873600),
  ((2, 1, 0, 1, 1), 5190063027798751177605120),
  ((2, 1, 0, 2, 0), 12716185574977778609029120),
  ((2, 1, 1, 0, 1), 2528625813048238803517440),
  ((2, 1, 1, 1, 0), 15381604912972547793879040),
  ((2, 1, 2, 0, 0), 4650035198376386234941440),
  ((2, 2, 0, 0, 1), 1383788410442250634035200),
  ((2, 2, 0, 1, 0), 4507221566417786209566720),
  ((2, 2, 1, 0, 0), 2473402402885316416307200),
  ((2, 3, 0, 0, 0), 571903920288429235363840),
  ((3, 0, 0, 0, 2), 679110998610249332817920),
  ((3, 0, 0, 1, 1), 2082495128650168024432640),
  ((3, 0, 0, 2, 0), 4672410278796035400663040),
  ((3, 0, 1, 0, 1), 1060535038630847195381760),
  ((3, 0, 1, 1, 0), 5711799251250466133114880),
  ((3, 0, 2, 0, 0), 1718962522273034571612160),
  ((3, 1, 0, 0, 1), 1034431788743716205363200),
  ((3, 1, 0, 1, 0), 3230045382789342146068480),
  ((3, 1, 1, 0, 0), 1736051127827734196387840),
  ((3, 2, 0, 0, 0), 582594842167657333800960),
  ((4, 0, 0, 0, 1), 290544199999032827248640),
  ((4, 0, 0, 1, 0), 921043261520510682398720),
  ((4, 0, 1, 0, 0), 505071350916445955031040),
  ((4, 1, 0, 0, 0), 318619673158602712924160),
  ((5, 0, 0, 0, 0), 74123232396822160769024)
]


private theorem polynomial54_degree : ∀ t ∈ polynomial54, degree t.1 = 5 := by decide +kernel

private theorem polynomial54_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial54 x :=
  eval_nonnegative polynomial54 (by decide +kernel) x hx


private theorem polynomial52_split_1_2 (x : Point) :
    eval (splitRaw 1 2 polynomial52) x = eval polynomial53 x :=
  eval_eq_of_pack (splitRaw 1 2 polynomial52) polynomial53
    (splitRaw_homogeneous polynomial52 1 2 (by decide) polynomial52_degree)
    polynomial53_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial52_split_2_1 (x : Point) :
    eval (splitRaw 2 1 polynomial52) x = eval polynomial54 x :=
  eval_eq_of_pack (splitRaw 2 1 polynomial52) polynomial54
    (splitRaw_homogeneous polynomial52 2 1 (by decide) polynomial52_degree)
    polynomial54_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial52_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial52 x := by
  exact splitRaw_nonnegative 1 2 (by decide) polynomial52
    (summed_exponents_le_five polynomial52_degree (by decide))
    (summed_exponents_le_five polynomial52_degree (by decide))
    (fun z hz => (polynomial52_split_1_2 z).symm ▸ polynomial53_nonnegative z hz)
    (fun z hz => (polynomial52_split_2_1 z).symm ▸ polynomial54_nonnegative z hz) x hx


private theorem polynomial48_split_0_2 (x : Point) :
    eval (splitRaw 0 2 polynomial48) x = eval polynomial49 x :=
  eval_eq_of_pack (splitRaw 0 2 polynomial48) polynomial49
    (splitRaw_homogeneous polynomial48 0 2 (by decide) polynomial48_degree)
    polynomial49_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial48_split_2_0 (x : Point) :
    eval (splitRaw 2 0 polynomial48) x = eval polynomial52 x :=
  eval_eq_of_pack (splitRaw 2 0 polynomial48) polynomial52
    (splitRaw_homogeneous polynomial48 2 0 (by decide) polynomial48_degree)
    polynomial52_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial48_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial48 x := by
  exact splitRaw_nonnegative 0 2 (by decide) polynomial48
    (summed_exponents_le_five polynomial48_degree (by decide))
    (summed_exponents_le_five polynomial48_degree (by decide))
    (fun z hz => (polynomial48_split_0_2 z).symm ▸ polynomial49_nonnegative z hz)
    (fun z hz => (polynomial48_split_2_0 z).symm ▸ polynomial52_nonnegative z hz) x hx


private noncomputable def polynomial55 : Polynomial := [
  ((0, 0, 0, 0, 5), 116726773618931699712),
  ((0, 0, 0, 1, 4), 774865414183632660480),
  ((0, 0, 0, 2, 3), 2759975912615142072320),
  ((0, 0, 0, 3, 2), 6455587187578239139840),
  ((0, 0, 0, 4, 1), 8284599951268719575040),
  ((0, 0, 0, 5, 0), 4133238933663327748096),
  ((0, 0, 1, 0, 4), 583633868094658498560),
  ((0, 0, 1, 1, 3), 2920872832804459069440),
  ((0, 0, 1, 2, 2), 9359915956615211499520),
  ((0, 0, 1, 3, 1), 17790611151121854300160),
  ((0, 0, 1, 4, 0), 11942916129974238740480),
  ((0, 0, 2, 0, 3), 988678912259245424640),
  ((0, 0, 2, 1, 2), 5151785956337242193920),
  ((0, 0, 2, 2, 1), 18482143308813305610240),
  ((0, 0, 2, 3, 0), 20053105750200253480960),
  ((0, 0, 3, 0, 2), 631501264399102279680),
  ((0, 0, 3, 1, 1), 6732751753631228559360),
  ((0, 0, 3, 2, 0), 14011996392888826920960),
  ((0, 0, 4, 0, 1), 1094035737622239150080),
  ((0, 0, 4, 1, 0), 5710173155964639150080),
  ((0, 0, 5, 0, 0), 984306291006655496192),
  ((0, 1, 0, 0, 4), 392402322005684336640),
  ((0, 1, 0, 1, 3), 321793840378633994240),
  ((0, 1, 0, 2, 2), -646929649504294420480),
  ((0, 1, 0, 3, 1), 2442822497168830300160),
  ((0, 1, 0, 4, 0), 3219637591631838740480),
  ((0, 1, 1, 0, 3), 1391020464092665774080),
  ((0, 1, 1, 1, 2), -106151422444527452160),
  ((0, 1, 1, 2, 1), 5264517588887539220480),
  ((0, 1, 1, 3, 0), 12077837371350906961920),
  ((0, 1, 2, 0, 2), -291245426362199080960),
  ((0, 1, 2, 1, 1), -1806188706725386321920),
  ((0, 1, 2, 2, 0), 7294040081092080762880),
  ((0, 1, 3, 0, 1), -1093606274344067399680),
  ((0, 1, 3, 1, 0), 2806429921368956600320),
  ((0, 1, 4, 0, 0), 305394036690877480960),
  ((0, 2, 0, 0, 3), 1230123543903348776960),
  ((0, 2, 0, 1, 2), 540778227059766968320),
  ((0, 2, 0, 2, 1), 1600283843134293770240),
  ((0, 2, 0, 3, 0), 5638562188087229480960),
  ((0, 2, 1, 0, 2), 1538849469359831613440),
  ((0, 2, 1, 1, 1), 1176914579775661998080),
  ((0, 2, 1, 2, 0), 10397084743847408762880),
  ((0, 2, 2, 0, 1), 1133061781174423060480),
  ((0, 2, 2, 1, 0), 9927573323368762900480),
  ((0, 2, 3, 0, 0), 2879216092913530961920),
  ((0, 3, 0, 0, 2), 845640237219965419520),
  ((0, 3, 0, 1, 1), -282246175572421181440),
  ((0, 3, 0, 2, 0), 1292827641144376360960),
  ((0, 3, 1, 0, 1), 107698488165306859520),
  ((0, 3, 1, 1, 0), 2889749936369655480320),
  ((0, 3, 2, 0, 0), 1046304367602104401920),
  ((0, 4, 0, 0, 1), 124410787975758725120),
  ((0, 4, 0, 1, 0), 798461147612639559680),
  ((0, 4, 1, 0, 0), 476304694681277890560),
  ((0, 5, 0, 0, 0), 30829648349983244288),
  ((1, 0, 0, 0, 4), 440210208527927877120),
  ((1, 0, 0, 1, 3), 971563588485090263040),
  ((1, 0, 0, 2, 2), 1854781752025582059520),
  ((1, 0, 0, 3, 1), 6279769660657086300160),
  ((1, 0, 0, 4, 0), 5400457226217438740480),
  ((1, 0, 1, 0, 3), 1626899216164157829120),
  ((1, 0, 1, 1, 2), 1997913577694457200640),
  ((1, 0, 1, 2, 1), 9366404297822277140480),
  ((1, 0, 1, 3, 0), 13994200626225018961920),
  ((1, 0, 2, 0, 2), 523075114422784757760),
  ((1, 0, 2, 1, 1), 2385319132457845063680),
  ((1, 0, 2, 2, 0), 11824872099075650682880),
  ((1, 0, 3, 0, 1), -504454073558499409920),
  ((1, 0, 3, 1, 0), 4102254961848730910720),
  ((1, 0, 4, 0, 0), 502554461923717898240),
  ((1, 1, 0, 0, 3), 2282234843843225395200),
  ((1, 1, 0, 1, 2), 286263651337750282240),
  ((1, 1, 0, 2, 1), -106500386326704619520),
  ((1, 1, 0, 3, 0), 6386572347580282961920),
  ((1, 1, 1, 0, 2), 3506295307928862597120),
  ((1, 1, 1, 1, 1), 263054570857726607360),
  ((1, 1, 1, 2, 0), 12182899103657093365760),
  ((1, 1, 2, 0, 1), 473158825735520010240),
  ((1, 1, 2, 1, 0), 8228271811531984732160),
  ((1, 1, 3, 0, 0), 1936199512090135592960),
  ((1, 2, 0, 0, 2), 3363163482259987456000),
  ((1, 2, 0, 1, 1), 369554957184431226880),
  ((1, 2, 0, 2, 0), 2603040582286668922880),
  ((1, 2, 1, 0, 1), 1972699447251087933440),
  ((1, 2, 1, 1, 0), 4672118171968229212160),
  ((1, 2, 2, 0, 0), 1813506180833325629440),
  ((1, 3, 0, 0, 1), 1191947979105914880000),
  ((1, 3, 0, 1, 0), 1379385059787706859520),
  ((1, 3, 1, 0, 0), 807173333153847541760),
  ((1, 4, 0, 0, 0), 58740401629997056000),
  ((2, 0, 0, 0, 3), 1081524071452988198400),
  ((2, 0, 0, 1, 2), 232496608053271429120),
  ((2, 0, 0, 2, 1), 175099005292762890240),
  ((2, 0, 0, 3, 0), 2871557139273661480960),
  ((2, 0, 1, 0, 2), 1949495950480350182400),
  ((2, 0, 1, 1, 1), 470266642644956282880),
  ((2, 0, 1, 2, 0), 4877399668892800122880),
  ((2, 0, 2, 0, 1), 183509015586920396800),
  ((2, 0, 2, 1, 0), 2239740211160414945280),
  ((2, 0, 3, 0, 0), 174992865967228211200),
  ((2, 1, 0, 0, 2), 3666495292907428935680),
  ((2, 1, 0, 1, 1), 590335274704386785280),
  ((2, 1, 0, 2, 0), 1140127919964615802880),
  ((2, 1, 1, 0, 1), 3165860832833271296000),
  ((2, 1, 1, 1, 0), 2273470500144461250560),
  ((2, 1, 2, 0, 0), 815832442573500313600),
  ((2, 2, 0, 0, 1), 2870693195481077903360),
  ((2, 2, 0, 1, 0), 1133342580179845447680),
  ((2, 2, 1, 0, 0), 965890596361115136000),
  ((2, 3, 0, 0, 0), 266146204180794941440),
  ((3, 0, 0, 0, 2), 1224713693242737642240),
  ((3, 0, 0, 1, 1), 221003433442920284160),
  ((3, 0, 0, 2, 0), 155234717183882280960),
  ((3, 0, 1, 0, 1), 1329921899753427287040),
  ((3, 0, 1, 1, 0), 420989190333541253120),
  ((3, 0, 2, 0, 0), 118787331334389283840),
  ((3, 1, 0, 0, 1), 2438840366063934289920),
  ((3, 1, 0, 1, 0), 531508946299317944320),
  ((3, 1, 1, 0, 0), 844404936394555258880),
  ((3, 2, 0, 0, 0), 578650463244896286720),
  ((4, 0, 0, 0, 1), 682127631992284199360),
  ((4, 0, 0, 1, 0), 112721846874939361280),
  ((4, 0, 1, 0, 0), 284084286565657400960),
  ((4, 1, 0, 0, 0), 455446726256375440640),
  ((5, 0, 0, 0, 0), 118066015482297880544)
]


private theorem polynomial55_degree : ∀ t ∈ polynomial55, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial56 : Polynomial := [
  ((0, 0, 0, 0, 5), 2740133313073672202240),
  ((0, 0, 0, 1, 4), 4307304907324504002560),
  ((0, 0, 0, 2, 3), 20024630989558071132160),
  ((0, 0, 0, 3, 2), 116295774982674391367680),
  ((0, 0, 0, 4, 1), 184067800686408933048320),
  ((0, 0, 0, 5, 0), 132263645877226487939072),
  ((0, 0, 1, 0, 4), 8195013968787481272320),
  ((0, 0, 1, 1, 3), 27525543706020996382720),
  ((0, 0, 1, 2, 2), 200172146314801275863040),
  ((0, 0, 1, 3, 1), 477895176359564180193280),
  ((0, 0, 1, 4, 0), 382173316159175639695360),
  ((0, 0, 2, 0, 3), 11507198538694295224320),
  ((0, 0, 2, 1, 2), 106185364583844950179840),
  ((0, 0, 2, 2, 1), 412418934238486181969920),
  ((0, 0, 2, 3, 0), 641699384006408111390720),
  ((0, 0, 3, 0, 2), 19336888663748526735360),
  ((0, 0, 3, 1, 1), 152626906800002962554880),
  ((0, 0, 3, 2, 0), 448383884572442461470720),
  ((0, 0, 4, 0, 1), 22390876389009866096640),
  ((0, 0, 4, 1, 0), 182725540990868452802560),
  ((0, 0, 5, 0, 0), 31497801312212975878144),
  ((0, 1, 0, 0, 4), 12082723030250458542080),
  ((0, 1, 0, 1, 3), 15001825432925850501120),
  ((0, 1, 0, 2, 2), 51456967681579377623040),
  ((0, 1, 0, 3, 1), 219519149973492628193280),
  ((0, 1, 0, 4, 0), 103028402932218839695360),
  ((0, 1, 1, 0, 3), 26788134584133444567040),
  ((0, 1, 1, 1, 2), 87335420369726103879680),
  ((0, 1, 1, 2, 1), 416938993225317707939840),
  ((0, 1, 1, 3, 0), 386490795883229022781440),
  ((0, 1, 2, 0, 2), 40910329910343681966080),
  ((0, 1, 2, 1, 1), 288783327040194231664640),
  ((0, 1, 2, 2, 0), 233409282594946584412160),
  ((0, 1, 3, 0, 1), 74637214583727912386560),
  ((0, 1, 3, 1, 0), 89805757483806611210240),
  ((0, 1, 4, 0, 0), 9772609174108079390720),
  ((0, 2, 0, 0, 3), 19287221867670519316480),
  ((0, 2, 0, 1, 2), 35878452688146726256640),
  ((0, 2, 0, 2, 1), 87660268265078765649920),
  ((0, 2, 0, 3, 0), 180433990018791343390720),
  ((0, 2, 1, 0, 2), 37758184815547356282880),
  ((0, 2, 1, 1, 1), 157538630222154055024640),
  ((0, 2, 1, 2, 0), 332706711803117080412160),
  ((0, 2, 2, 0, 1), 68351598143691780259840),
  ((0, 2, 2, 1, 0), 317682346347800412815360),
  ((0, 2, 3, 0, 0), 92134914973232990781440),
  ((0, 3, 0, 0, 2), 13212638980982662103040),
  ((0, 3, 0, 1, 1), 46585574638050192916480),
  ((0, 3, 0, 2, 0), 41370484516620043550720),
  ((0, 3, 1, 0, 1), 32206676270246694748160),
  ((0, 3, 1, 1, 0), 92471997963828975370240),
  ((0, 3, 2, 0, 0), 33481739763267340861440),
  ((0, 4, 0, 0, 1), 4456944475610799144960),
  ((0, 4, 0, 1, 0), 25550756723604465909760),
  ((0, 4, 1, 0, 0), 15241750229800892497920),
  ((0, 5, 0, 0, 0), 986548747199463817216),
  ((1, 0, 0, 0, 4), 14672593830734105328640),
  ((1, 0, 0, 1, 3), 12027069027179914526720),
  ((1, 0, 0, 2, 2), 34810575583884370903040),
  ((1, 0, 0, 3, 1), 202661472131797908193280),
  ((1, 0, 0, 4, 0), 172814631238958039695360),
  ((1, 0, 1, 0, 3), 31652269217991823605760),
  ((1, 0, 1, 1, 2), 55464690564163304161280),
  ((1, 0, 1, 2, 1), 344788854423669928099840),
  ((1, 0, 1, 3, 0), 447814420039200606781440),
  ((1, 0, 2, 0, 2), 22477920967933043179520),
  ((1, 0, 2, 1, 1), 169817455103837276733440),
  ((1, 0, 2, 2, 0), 378395907170420821852160),
  ((1, 0, 3, 0, 1), 22907927016506178928640),
  ((1, 0, 3, 1, 0), 131272158779159389143040),
  ((1, 0, 4, 0, 0), 16081742781558972743680),
  ((1, 1, 0, 0, 3), 51277469408803732684800),
  ((1, 1, 0, 1, 2), 41308229960557866516480),
  ((1, 1, 0, 2, 1), 81593292451946131619840),
  ((1, 1, 0, 3, 0), 204370315122569054781440),
  ((1, 1, 1, 0, 2), 78985713615140648714240),
  ((1, 1, 1, 1, 1), 153716654636706960506880),
  ((1, 1, 1, 2, 0), 389852771317026987704320),
  ((1, 1, 2, 0, 1), 65602738998434740305920),
  ((1, 1, 2, 1, 0), 263304697969023511429120),
  ((1, 1, 3, 0, 0), 61958384386884338974720),
  ((1, 2, 0, 0, 2), 58331598634861715456000),
  ((1, 2, 0, 1, 1), 72123362184760828887040),
  ((1, 2, 0, 2, 0), 83297298633173405532160),
  ((1, 2, 1, 0, 1), 70307511147402088939520),
  ((1, 2, 1, 1, 0), 149507781502983334789120),
  ((1, 2, 2, 0, 0), 58032197786666420142080),
  ((1, 3, 0, 0, 1), 22830553370014449664000),
  ((1, 3, 0, 1, 0), 44140321913206619504640),
  ((1, 3, 1, 0, 0), 25829546660923121336320),
  ((1, 4, 0, 0, 0), 1879692852159905792000),
  ((2, 0, 0, 0, 3), 31539435056089159915520),
  ((2, 0, 0, 1, 2), 15649395703500029296640),
  ((2, 0, 0, 2, 1), 21043630804118059089920),
  ((2, 0, 0, 3, 0), 91889828456757167390720),
  ((2, 0, 1, 0, 2), 48649979037397892915200),
  ((2, 0, 1, 1, 1), 43899794284630680535040),
  ((2, 0, 1, 2, 0), 156076789404569603932160),
  ((2, 0, 2, 0, 1), 15989463330566731366400),
  ((2, 0, 2, 1, 0), 71671686757133278248960),
  ((2, 0, 3, 0, 0), 5599771710951302758400),
  ((2, 1, 0, 0, 2), 81650562371295756533760),
  ((2, 1, 0, 1, 1), 45712326961025242890240),
  ((2, 1, 0, 2, 0), 36484093438867705692160),
  ((2, 1, 1, 0, 1), 81562272408888025088000),
  ((2, 1, 1, 1, 0), 72751056004622760017920),
  ((2, 1, 2, 0, 0), 26106638162352010035200),
  ((2, 2, 0, 0, 1), 58706108928375403642880),
  ((2, 2, 0, 1, 0), 36266962565755054325760),
  ((2, 2, 1, 0, 0), 30908499083555684352000),
  ((2, 3, 0, 0, 0), 8516678533785438126080),
  ((3, 0, 0, 0, 2), 33937636180412545751040),
  ((3, 0, 0, 1, 1), 12040198075875811655680),
  ((3, 0, 0, 2, 0), 4967510949884232990720),
  ((3, 0, 1, 0, 1), 34789229378367720734720),
  ((3, 0, 1, 1, 0), 13471654090673320099840),
  ((3, 0, 2, 0, 0), 3801194602700457082880),
  ((3, 1, 0, 0, 1), 57538260680859629813760),
  ((3, 1, 0, 1, 0), 17008286281578174218240),
  ((3, 1, 1, 0, 0), 27020957964625768284160),
  ((3, 2, 0, 0, 0), 18516814823836681175040),
  ((4, 0, 0, 0, 1), 18201189731978554240000),
  ((4, 0, 0, 1, 0), 3607099099998059560960),
  ((4, 0, 1, 0, 0), 9090697170101036830720),
  ((4, 1, 0, 0, 0), 14574295240204014100480),
  ((5, 0, 0, 0, 0), 3778112495433532177408)
]


private theorem polynomial56_degree : ∀ t ∈ polynomial56, degree t.1 = 5 := by decide +kernel

private theorem polynomial56_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial56 x :=
  eval_nonnegative polynomial56 (by decide +kernel) x hx


private noncomputable def polynomial57 : Polynomial := [
  ((0, 0, 0, 0, 5), 3735256755805814390784),
  ((0, 0, 0, 1, 4), 24795693253876245135360),
  ((0, 0, 0, 2, 3), 88319229203684546314240),
  ((0, 0, 0, 3, 2), 206578790002503652474880),
  ((0, 0, 0, 4, 1), 265107198440599026401280),
  ((0, 0, 0, 5, 0), 132263645877226487939072),
  ((0, 0, 1, 0, 4), 18676283779029071953920),
  ((0, 0, 1, 1, 3), 93467930649742690222080),
  ((0, 0, 1, 2, 2), 299517310611686767984640),
  ((0, 0, 1, 3, 1), 569299556835899337605120),
  ((0, 0, 1, 4, 0), 382173316159175639695360),
  ((0, 0, 2, 0, 3), 31637725192295853588480),
  ((0, 0, 2, 1, 2), 164857150602791750205440),
  ((0, 0, 2, 2, 1), 591428585882025779527680),
  ((0, 0, 2, 3, 0), 641699384006408111390720),
  ((0, 0, 3, 0, 2), 20208040460771272949760),
  ((0, 0, 3, 1, 1), 215448056116199313899520),
  ((0, 0, 3, 2, 0), 448383884572442461470720),
  ((0, 0, 4, 0, 1), 35009143603911652802560),
  ((0, 0, 4, 1, 0), 182725540990868452802560),
  ((0, 0, 5, 0, 0), 31497801312212975878144),
  ((0, 1, 0, 0, 4), 15616579041605485363200),
  ((0, 1, 0, 1, 3), 54740087953810634178560),
  ((0, 1, 0, 2, 2), 122127969413458108743680),
  ((0, 1, 0, 3, 1), 245663949957204937277440),
  ((0, 1, 0, 4, 0), 184067800686408933048320),
  ((0, 1, 1, 0, 3), 59608894983540796293120),
  ((0, 1, 1, 1, 2), 138503473215501596098560),
  ((0, 1, 1, 2, 1), 383749592033887395512320),
  ((0, 1, 1, 3, 0), 477895176359564180193280),
  ((0, 1, 2, 0, 2), 42796660966648595087360),
  ((0, 1, 2, 1, 1), 135958131295185569054720),
  ((0, 1, 2, 2, 0), 412418934238486181969920),
  ((0, 1, 3, 0, 1), 2710340071266194554880),
  ((0, 1, 3, 1, 0), 152626906800002962554880),
  ((0, 1, 4, 0, 0), 22390876389009866096640),
  ((0, 2, 0, 0, 3), 31736004544923224965120),
  ((0, 2, 0, 1, 2), 49242817866379719311360),
  ((0, 2, 0, 2, 1), 68690818255769049169920),
  ((0, 2, 0, 3, 0), 116295774982674391367680),
  ((0, 2, 1, 0, 2), 73709712561646239416320),
  ((0, 2, 1, 1, 1), 77817841866399874416640),
  ((0, 2, 1, 2, 0), 200172146314801275863040),
  ((0, 2, 2, 0, 1), 28132861321822089379840),
  ((0, 2, 2, 1, 0), 106185364583844950179840),
  ((0, 2, 3, 0, 0), 19336888663748526735360),
  ((0, 3, 0, 0, 2), 32230770148613739069440),
  ((0, 3, 0, 1, 1), 19456613825670181519360),
  ((0, 3, 0, 2, 0), 20024630989558071132160),
  ((0, 3, 1, 0, 1), 38771977166166405611520),
  ((0, 3, 1, 1, 0), 27525543706020996382720),
  ((0, 3, 2, 0, 0), 11507198538694295224320),
  ((0, 4, 0, 0, 1), 15318610100486263480320),
  ((0, 4, 0, 1, 0), 4307304907324504002560),
  ((0, 4, 1, 0, 0), 8195013968787481272320),
  ((0, 5, 0, 0, 0), 2740133313073672202240),
  ((1, 0, 0, 0, 4), 14086726672893692067840),
  ((1, 0, 0, 1, 3), 31090034831522888417280),
  ((1, 0, 0, 2, 2), 59353016064818625904640),
  ((1, 0, 0, 3, 1), 200952629141026761605120),
  ((1, 0, 0, 4, 0), 172814631238958039695360),
  ((1, 0, 1, 0, 3), 52060774917253050531840),
  ((1, 0, 1, 1, 2), 63933234486222630420480),
  ((1, 0, 1, 2, 1), 299724937530312868495360),
  ((1, 0, 1, 3, 0), 447814420039200606781440),
  ((1, 0, 2, 0, 2), 16738403661529112248320),
  ((1, 0, 2, 1, 1), 76330212238651042037760),
  ((1, 0, 2, 2, 0), 378395907170420821852160),
  ((1, 0, 3, 0, 1), -16142530353871981117440),
  ((1, 0, 3, 1, 0), 131272158779159389143040),
  ((1, 0, 4, 0, 0), 16081742781558972743680),
  ((1, 1, 0, 0, 3), 64689210847278990458880),
  ((1, 1, 0, 1, 2), 51215270668688337141760),
  ((1, 1, 0, 2, 1), 57649009883591351992320),
  ((1, 1, 0, 3, 0), 202661472131797908193280),
  ((1, 1, 1, 0, 2), 134191887302741377351680),
  ((1, 1, 1, 1, 1), 68142107619946256138240),
  ((1, 1, 1, 2, 0), 344788854423669928099840),
  ((1, 1, 2, 0, 1), 24308944873297432412160),
  ((1, 1, 2, 1, 0), 169817455103837276733440),
  ((1, 1, 3, 0, 0), 22907927016506178928640),
  ((1, 2, 0, 0, 2), 102809034119657847234560),
  ((1, 2, 0, 1, 1), 30854184202521620643840),
  ((1, 2, 0, 2, 0), 34810575583884370903040),
  ((1, 2, 1, 0, 1), 110927901692810292920320),
  ((1, 2, 1, 1, 0), 55464690564163304161280),
  ((1, 2, 2, 0, 0), 22477920967933043179520),
  ((1, 3, 0, 0, 1), 66103281237069109944320),
  ((1, 3, 0, 1, 0), 12027069027179914526720),
  ((1, 3, 1, 0, 0), 31652269217991823605760),
  ((1, 4, 0, 0, 0), 14672593830734105328640),
  ((2, 0, 0, 0, 3), 34608770286495622348800),
  ((2, 0, 0, 1, 2), 7439891457704685731840),
  ((2, 0, 0, 2, 1), 5603168169368412487680),
  ((2, 0, 0, 3, 0), 91889828456757167390720),
  ((2, 0, 1, 0, 2), 62383870415371205836800),
  ((2, 0, 1, 1, 1), 15048532564638601052160),
  ((2, 0, 1, 2, 0), 156076789404569603932160),
  ((2, 0, 2, 0, 1), 5872288498781452697600),
  ((2, 0, 2, 1, 0), 71671686757133278248960),
  ((2, 0, 3, 0, 0), 5599771710951302758400),
  ((2, 1, 0, 0, 2), 110577080116262296494080),
  ((2, 1, 0, 1, 1), 16885255852974874296320),
  ((2, 1, 0, 2, 0), 21043630804118059089920),
  ((2, 1, 1, 0, 1), 113037643740703546572800),
  ((2, 1, 1, 1, 0), 43899794284630680535040),
  ((2, 1, 2, 0, 0), 15989463330566731366400),
  ((2, 2, 0, 0, 1), 107586047965239202959360),
  ((2, 2, 0, 1, 0), 15649395703500029296640),
  ((2, 2, 1, 0, 0), 48649979037397892915200),
  ((2, 3, 0, 0, 0), 31539435056089159915520),
  ((3, 0, 0, 0, 2), 39190838183767604551680),
  ((3, 0, 0, 1, 1), 7072109870173449093120),
  ((3, 0, 0, 2, 0), 4967510949884232990720),
  ((3, 0, 1, 0, 1), 42557500792109673185280),
  ((3, 0, 1, 1, 0), 13471654090673320099840),
  ((3, 0, 2, 0, 0), 3801194602700457082880),
  ((3, 1, 0, 0, 1), 78212284040790553190400),
  ((3, 1, 0, 1, 0), 12040198075875811655680),
  ((3, 1, 1, 0, 0), 34789229378367720734720),
  ((3, 2, 0, 0, 0), 33937636180412545751040),
  ((4, 0, 0, 0, 1), 21828084223753094379520),
  ((4, 0, 0, 1, 0), 3607099099998059560960),
  ((4, 0, 1, 0, 0), 9090697170101036830720),
  ((4, 1, 0, 0, 0), 18201189731978554240000),
  ((5, 0, 0, 0, 0), 3778112495433532177408)
]


private theorem polynomial57_degree : ∀ t ∈ polynomial57, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial58 : Polynomial := [
  ((0, 0, 0, 0, 5), 140764251104026641563648),
  ((0, 0, 0, 1, 4), 1362588743226956904529920),
  ((0, 0, 0, 2, 3), 5710596041079358221189120),
  ((0, 0, 0, 3, 2), 11340621846758488811765760),
  ((0, 0, 0, 4, 1), 10356488233596394657546240),
  ((0, 0, 0, 5, 0), 4232436668071247614050304),
  ((0, 0, 1, 0, 4), 880202873045292177162240),
  ((0, 0, 1, 1, 3), 7201714256669591774167040),
  ((0, 0, 1, 2, 2), 22620209088744525691617280),
  ((0, 0, 1, 3, 1), 29643173197579448966184960),
  ((0, 0, 1, 4, 0), 12229546117093620470251520),
  ((0, 0, 2, 0, 3), 2469178885280837392138240),
  ((0, 0, 2, 1, 2), 15260436519172803269754880),
  ((0, 0, 2, 2, 1), 30985283833589650623037440),
  ((0, 0, 2, 3, 0), 20534380288205059564503040),
  ((0, 0, 3, 0, 2), 3801781023988381143531520),
  ((0, 0, 3, 1, 1), 15141603521274770001756160),
  ((0, 0, 3, 2, 0), 14348284306318158767063040),
  ((0, 0, 4, 0, 1), 3079970402639624515092480),
  ((0, 0, 4, 1, 0), 5847217311707790489681920),
  ((0, 0, 5, 0, 0), 1007929641990815228100608),
  ((0, 1, 0, 0, 4), 286246702904141874790400),
  ((0, 1, 0, 1, 3), 1927314397058003047546880),
  ((0, 1, 0, 2, 2), 7346371965486653489807360),
  ((0, 1, 0, 3, 1), 11576946021068305879531520),
  ((0, 1, 0, 4, 0), 5890169621965085857546240),
  ((0, 1, 1, 0, 3), 971586970746704138076160),
  ((0, 1, 1, 1, 2), 6946403649647052974981120),
  ((0, 1, 1, 2, 1), 19337399368173756151234560),
  ((0, 1, 1, 3, 0), 15292645643506053766184960),
  ((0, 1, 2, 0, 2), 1482183516116051002654720),
  ((0, 1, 2, 1, 1), 9501421627123111307509760),
  ((0, 1, 2, 2, 0), 13197405895631557823037440),
  ((0, 1, 3, 0, 1), 1476381530036890543063040),
  ((0, 1, 3, 1, 0), 4884061017600094801756160),
  ((0, 1, 4, 0, 0), 716508044448315715092480),
  ((0, 2, 0, 0, 3), 611661868368560321986560),
  ((0, 2, 0, 1, 2), 1865968194532996351262720),
  ((0, 2, 0, 2, 1), 4301807433129125200527360),
  ((0, 2, 0, 3, 0), 3721464799445580523765760),
  ((0, 2, 1, 0, 2), 1503888809572287987056640),
  ((0, 2, 1, 1, 1), 4643017136545436396421120),
  ((0, 2, 1, 2, 0), 6405508682073640827617280),
  ((0, 2, 2, 0, 1), 1378296437009082713374720),
  ((0, 2, 2, 1, 0), 3397931666683038405754880),
  ((0, 2, 3, 0, 0), 618780437239952855531520),
  ((0, 3, 0, 0, 2), 660079566827795519242240),
  ((0, 3, 0, 1, 1), 751714520507058846433280),
  ((0, 3, 0, 2, 0), 640788191665858276229120),
  ((0, 3, 1, 0, 1), 988581987896879936962560),
  ((0, 3, 1, 1, 0), 880817398592671884247040),
  ((0, 3, 2, 0, 0), 368230353238217447178240),
  ((0, 4, 0, 0, 1), 376217985108379916042240),
  ((0, 4, 0, 1, 0), 137833757034384128081920),
  ((0, 4, 1, 0, 0), 262240447001199400714240),
  ((0, 5, 0, 0, 0), 87684266018357510471680),
  ((1, 0, 0, 0, 4), 165650235358725692948480),
  ((1, 0, 0, 1, 3), 1210502561342223800074240),
  ((1, 0, 0, 2, 2), 5899790886124418530017280),
  ((1, 0, 0, 3, 1), 10380272786883637894184960),
  ((1, 0, 0, 4, 0), 5530068199646657270251520),
  ((1, 0, 1, 0, 3), 405747849219724890603520),
  ((1, 0, 1, 1, 2), 4883281082408023055400960),
  ((1, 0, 1, 2, 1), 16904268029938472195194880),
  ((1, 0, 1, 3, 0), 14330061441254419417006080),
  ((1, 0, 2, 0, 2), 518410154314136042864640),
  ((1, 0, 2, 1, 1), 7522347017218067351470080),
  ((1, 0, 2, 2, 0), 12108669029453466299269120),
  ((1, 0, 3, 0, 1), 770951052357822557716480),
  ((1, 0, 3, 1, 0), 4200709080933100452577280),
  ((1, 0, 4, 0, 0), 514615769009887127797760),
  ((1, 1, 0, 0, 3), 984391880159295916605440),
  ((1, 1, 0, 1, 2), 2313398667139774960107520),
  ((1, 1, 0, 2, 1), 6439005828916180481474560),
  ((1, 1, 0, 3, 0), 6485167108217533062184960),
  ((1, 1, 1, 0, 2), 2012268464790838231695360),
  ((1, 1, 1, 1, 1), 6524432285241932953681920),
  ((1, 1, 1, 2, 0), 11033243341557437699194880),
  ((1, 1, 2, 0, 1), 1488523614765055507169280),
  ((1, 1, 2, 1, 0), 5434158563322792855470080),
  ((1, 1, 3, 0, 0), 733053664528197725716480),
  ((1, 2, 0, 0, 2), 1889718854243209466675200),
  ((1, 2, 0, 1, 1), 1381101996266958796881920),
  ((1, 2, 0, 2, 0), 1113938418684299868897280),
  ((1, 2, 1, 0, 1), 2494139898058822068469760),
  ((1, 2, 1, 1, 0), 1774870098053225733160960),
  ((1, 2, 2, 0, 0), 719293470973857381744640),
  ((1, 3, 0, 0, 1), 1564088807280974936801280),
  ((1, 3, 0, 1, 0), 384866208869757264855040),
  ((1, 3, 1, 0, 0), 1012872614975738355384320),
  ((1, 4, 0, 0, 0), 469523002583491370516480),
  ((2, 0, 0, 0, 3), 433858803646398334566400),
  ((2, 0, 0, 1, 2), 753280886235812520263680),
  ((2, 0, 0, 2, 1), 2586879321183008262717440),
  ((2, 0, 0, 3, 0), 2940474510616229356503040),
  ((2, 0, 1, 0, 2), 727422100366304156057600),
  ((2, 0, 1, 1, 1), 2534270497262482520801280),
  ((2, 0, 1, 2, 0), 4994457260946227325829120),
  ((2, 0, 2, 0, 1), 362745658106165775564800),
  ((2, 0, 2, 1, 0), 2293493976228264903966720),
  ((2, 0, 3, 0, 0), 179192694750441688268800),
  ((2, 1, 0, 0, 2), 1916833497500260595466240),
  ((2, 1, 0, 1, 1), 972560802201688877301760),
  ((2, 1, 0, 2, 0), 673396185731777890877440),
  ((2, 1, 1, 0, 1), 2320265126429392148889600),
  ((2, 1, 1, 1, 0), 1404793417108181777121280),
  ((2, 1, 2, 0, 0), 511662826578135403724800),
  ((2, 2, 0, 0, 1), 2499776432042193533992960),
  ((2, 2, 0, 1, 0), 500780662512000937492480),
  ((2, 2, 1, 0, 0), 1556799329196732573286400),
  ((2, 3, 0, 0, 0), 1009261921794853117296640),
  ((3, 0, 0, 0, 2), 684396268628621878558720),
  ((3, 0, 0, 1, 1), 328700223373548307087360),
  ((3, 0, 0, 2, 0), 158960350396295455703040),
  ((3, 0, 1, 0, 1), 802558239960169397616640),
  ((3, 0, 1, 1, 0), 431092930901546243194880),
  ((3, 0, 2, 0, 0), 121638227286414626652160),
  ((3, 1, 0, 0, 1), 1808024214706532382801920),
  ((3, 1, 0, 1, 0), 385286338428025972981760),
  ((3, 1, 1, 0, 0), 1113255340107767063511040),
  ((3, 2, 0, 0, 0), 1086004357773201464033280),
  ((4, 0, 0, 0, 1), 494700502301666099363840),
  ((4, 0, 0, 1, 0), 115427171199937905950720),
  ((4, 0, 1, 0, 0), 290902309443233178583040),
  ((4, 1, 0, 0, 0), 582438071423313735680000),
  ((5, 0, 0, 0, 0), 120899599853873029677056)
]


private theorem polynomial58_degree : ∀ t ∈ polynomial58, degree t.1 = 5 := by decide +kernel

private theorem polynomial58_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial58 x :=
  eval_nonnegative polynomial58 (by decide +kernel) x hx


private noncomputable def polynomial59 : Polynomial := [
  ((0, 0, 0, 0, 5), 119528216185786060505088),
  ((0, 0, 0, 1, 4), 793462184124039844331520),
  ((0, 0, 0, 2, 3), 2826215334517905482055680),
  ((0, 0, 0, 3, 2), 6610521280080116879196160),
  ((0, 0, 0, 4, 1), 8483430350099168844840960),
  ((0, 0, 0, 5, 0), 4232436668071247614050304),
  ((0, 0, 1, 0, 4), 597641080928930302525440),
  ((0, 0, 1, 1, 3), 3082411258643962732216320),
  ((0, 0, 1, 2, 2), 9031599971563846510837760),
  ((0, 0, 1, 3, 1), 15719314189454506280878080),
  ((0, 0, 1, 4, 0), 10356488233596394657546240),
  ((0, 0, 2, 0, 3), 1149563422931762282496000),
  ((0, 0, 2, 1, 2), 4752280816602218333470720),
  ((0, 0, 2, 2, 1), 11643367157731623635517440),
  ((0, 0, 2, 3, 0), 11340621846758488811765760),
  ((0, 0, 3, 0, 2), 1058125945079565637386240),
  ((0, 0, 3, 1, 1), 3698995689146063462072320),
  ((0, 0, 3, 2, 0), 5710596041079358221189120),
  ((0, 0, 4, 0, 1), 527439637994974238474240),
  ((0, 0, 4, 1, 0), 1362588743226956904529920),
  ((0, 0, 5, 0, 0), 140764251104026641563648),
  ((0, 1, 0, 0, 4), 499730529331375531622400),
  ((0, 1, 0, 1, 3), 1751682814521940293713920),
  ((0, 1, 0, 2, 2), 3908095021230659479797760),
  ((0, 1, 0, 3, 1), 7861246398630557992878080),
  ((0, 1, 0, 4, 0), 5890169621965085857546240),
  ((0, 1, 1, 0, 3), 1953203378399403803934720),
  ((0, 1, 1, 1, 2), 4843579793230935978147840),
  ((0, 1, 1, 2, 1), 10048088493772857807994880),
  ((0, 1, 1, 3, 0), 11576946021068305879531520),
  ((0, 1, 2, 0, 2), 2522582561335231169167360),
  ((0, 1, 2, 1, 1), 4617482732700965310300160),
  ((0, 1, 2, 2, 0), 7346371965486653489807360),
  ((0, 1, 3, 0, 1), 1318386652486430860247040),
  ((0, 1, 3, 1, 0), 1927314397058003047546880),
  ((0, 1, 4, 0, 0), 286246702904141874790400),
  ((0, 2, 0, 0, 3), 1015552145437543198883840),
  ((0, 2, 0, 1, 2), 1575770171724151017963520),
  ((0, 2, 0, 2, 1), 2198106184184609573437440),
  ((0, 2, 0, 3, 0), 3721464799445580523765760),
  ((0, 2, 1, 0, 2), 2702683619142654628986880),
  ((0, 2, 1, 1, 1), 2820855641586549008629760),
  ((0, 2, 1, 2, 0), 4301807433129125200527360),
  ((0, 2, 2, 0, 1), 2166082400639073944862720),
  ((0, 2, 2, 1, 0), 1865968194532996351262720),
  ((0, 2, 3, 0, 0), 611661868368560321986560),
  ((0, 3, 0, 0, 2), 1031384644755639650222080),
  ((0, 3, 0, 1, 1), 622611642421445808619520),
  ((0, 3, 0, 2, 0), 640788191665858276229120),
  ((0, 3, 1, 0, 1), 1651736279414302140006400),
  ((0, 3, 1, 1, 0), 751714520507058846433280),
  ((0, 3, 2, 0, 0), 660079566827795519242240),
  ((0, 4, 0, 0, 1), 490195523215560431370240),
  ((0, 4, 0, 1, 0), 137833757034384128081920),
  ((0, 4, 1, 0, 0), 376217985108379916042240),
  ((0, 5, 0, 0, 0), 87684266018357510471680),
  ((1, 0, 0, 0, 4), 450775253532598146170880),
  ((1, 0, 0, 1, 3), 994881114608732429352960),
  ((1, 0, 0, 2, 2), 1899296514074196028948480),
  ((1, 0, 0, 3, 1), 6430484132512856371363840),
  ((1, 0, 0, 4, 0), 5530068199646657270251520),
  ((1, 0, 1, 0, 3), 1734522905741245100851200),
  ((1, 0, 1, 1, 2), 2515253423692660730757120),
  ((1, 0, 1, 2, 1), 6694895514559201924874240),
  ((1, 0, 1, 3, 0), 10380272786883637894184960),
  ((1, 0, 2, 0, 2), 2059528707605203330007040),
  ((1, 0, 2, 1, 1), 2379734285645319745044480),
  ((1, 0, 2, 2, 0), 5899790886124418530017280),
  ((1, 0, 3, 0, 1), 919454033650080652984320),
  ((1, 0, 3, 1, 0), 1210502561342223800074240),
  ((1, 0, 4, 0, 0), 165650235358725692948480),
  ((1, 1, 0, 0, 3), 2070054747112927694684160),
  ((1, 1, 0, 1, 2), 1638888661398026788536320),
  ((1, 1, 0, 2, 1), 1844768316274923263754240),
  ((1, 1, 0, 3, 0), 6485167108217533062184960),
  ((1, 1, 1, 0, 2), 5252152317513253579653120),
  ((1, 1, 1, 1, 1), 2729162383317166886748160),
  ((1, 1, 1, 2, 0), 6439005828916180481474560),
  ((1, 1, 2, 0, 1), 3894082816164937267937280),
  ((1, 1, 2, 1, 0), 2313398667139774960107520),
  ((1, 1, 3, 0, 0), 984391880159295916605440),
  ((1, 2, 0, 0, 2), 3289889091829051111505920),
  ((1, 2, 0, 1, 1), 987333894480691860602880),
  ((1, 2, 0, 2, 0), 1113938418684299868897280),
  ((1, 2, 1, 0, 1), 5064735518914015798231040),
  ((1, 2, 1, 1, 0), 1381101996266958796881920),
  ((1, 2, 2, 0, 0), 1889718854243209466675200),
  ((1, 3, 0, 0, 1), 2115304999586211518218240),
  ((1, 3, 0, 1, 0), 384866208869757264855040),
  ((1, 3, 1, 0, 0), 1564088807280974936801280),
  ((1, 4, 0, 0, 0), 469523002583491370516480),
  ((2, 0, 0, 0, 3), 1107480649167859915161600),
  ((2, 0, 0, 1, 2), 238076526646549943418880),
  ((2, 0, 0, 2, 1), 179301381419789199605760),
  ((2, 0, 0, 3, 0), 2940474510616229356503040),
  ((2, 0, 1, 0, 2), 2659362900397729166131200),
  ((2, 0, 1, 1, 1), 478853047680767560253440),
  ((2, 0, 1, 2, 0), 2586879321183008262717440),
  ((2, 0, 2, 0, 1), 1875730721512085851340800),
  ((2, 0, 2, 1, 0), 753280886235812520263680),
  ((2, 0, 3, 0, 0), 433858803646398334566400),
  ((2, 1, 0, 0, 2), 3538466563720393487810560),
  ((2, 1, 0, 1, 1), 540328187295195977482240),
  ((2, 1, 0, 2, 0), 673396185731777890877440),
  ((2, 1, 1, 0, 1), 5347068863571650232975360),
  ((2, 1, 1, 1, 0), 972560802201688877301760),
  ((2, 1, 2, 0, 0), 1916833497500260595466240),
  ((2, 2, 0, 0, 1), 3442753534887654494699520),
  ((2, 2, 0, 1, 0), 500780662512000937492480),
  ((2, 2, 1, 0, 0), 2499776432042193533992960),
  ((2, 3, 0, 0, 0), 1009261921794853117296640),
  ((3, 0, 0, 0, 2), 1254106821880563345653760),
  ((3, 0, 0, 1, 1), 226307515845550370979840),
  ((3, 0, 0, 2, 0), 158960350396295455703040),
  ((3, 0, 1, 0, 1), 1935026834554318116618240),
  ((3, 0, 1, 1, 0), 328700223373548307087360),
  ((3, 0, 2, 0, 0), 684396268628621878558720),
  ((3, 1, 0, 0, 1), 2502793089305297702092800),
  ((3, 1, 0, 1, 0), 385286338428025972981760),
  ((3, 1, 1, 0, 0), 1808024214706532382801920),
  ((3, 2, 0, 0, 0), 1086004357773201464033280),
  ((4, 0, 0, 0, 1), 698498695160099020144640),
  ((4, 0, 0, 1, 0), 115427171199937905950720),
  ((4, 0, 1, 0, 0), 494700502301666099363840),
  ((4, 1, 0, 0, 0), 582438071423313735680000),
  ((5, 0, 0, 0, 0), 120899599853873029677056)
]


private theorem polynomial59_degree : ∀ t ∈ polynomial59, degree t.1 = 5 := by decide +kernel

private theorem polynomial59_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial59 x :=
  eval_nonnegative polynomial59 (by decide +kernel) x hx


private theorem polynomial57_split_2_4 (x : Point) :
    eval (splitRaw 2 4 polynomial57) x = eval polynomial58 x :=
  eval_eq_of_pack (splitRaw 2 4 polynomial57) polynomial58
    (splitRaw_homogeneous polynomial57 2 4 (by decide) polynomial57_degree)
    polynomial58_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial57_split_4_2 (x : Point) :
    eval (splitRaw 4 2 polynomial57) x = eval polynomial59 x :=
  eval_eq_of_pack (splitRaw 4 2 polynomial57) polynomial59
    (splitRaw_homogeneous polynomial57 4 2 (by decide) polynomial57_degree)
    polynomial59_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial57_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial57 x := by
  exact splitRaw_nonnegative 2 4 (by decide) polynomial57
    (summed_exponents_le_five polynomial57_degree (by decide))
    (summed_exponents_le_five polynomial57_degree (by decide))
    (fun z hz => (polynomial57_split_2_4 z).symm ▸ polynomial58_nonnegative z hz)
    (fun z hz => (polynomial57_split_4_2 z).symm ▸ polynomial59_nonnegative z hz) x hx


private theorem polynomial55_split_1_4 (x : Point) :
    eval (splitRaw 1 4 polynomial55) x = eval polynomial56 x :=
  eval_eq_of_pack (splitRaw 1 4 polynomial55) polynomial56
    (splitRaw_homogeneous polynomial55 1 4 (by decide) polynomial55_degree)
    polynomial56_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial55_split_4_1 (x : Point) :
    eval (splitRaw 4 1 polynomial55) x = eval polynomial57 x :=
  eval_eq_of_pack (splitRaw 4 1 polynomial55) polynomial57
    (splitRaw_homogeneous polynomial55 4 1 (by decide) polynomial55_degree)
    polynomial57_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial55_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial55 x := by
  exact splitRaw_nonnegative 1 4 (by decide) polynomial55
    (summed_exponents_le_five polynomial55_degree (by decide))
    (summed_exponents_le_five polynomial55_degree (by decide))
    (fun z hz => (polynomial55_split_1_4 z).symm ▸ polynomial56_nonnegative z hz)
    (fun z hz => (polynomial55_split_4_1 z).symm ▸ polynomial57_nonnegative z hz) x hx


private theorem polynomial47_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial47) x = eval polynomial48 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial47) polynomial48
    (splitRaw_homogeneous polynomial47 0 1 (by decide) polynomial47_degree)
    polynomial48_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial47_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial47) x = eval polynomial55 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial47) polynomial55
    (splitRaw_homogeneous polynomial47 1 0 (by decide) polynomial47_degree)
    polynomial55_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial47_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial47 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial47
    (summed_exponents_le_five polynomial47_degree (by decide))
    (summed_exponents_le_five polynomial47_degree (by decide))
    (fun z hz => (polynomial47_split_0_1 z).symm ▸ polynomial48_nonnegative z hz)
    (fun z hz => (polynomial47_split_1_0 z).symm ▸ polynomial55_nonnegative z hz) x hx


private theorem polynomial1_split_0_3 (x : Point) :
    eval (splitRaw 0 3 polynomial1) x = eval polynomial2 x :=
  eval_eq_of_pack (splitRaw 0 3 polynomial1) polynomial2
    (splitRaw_homogeneous polynomial1 0 3 (by decide) polynomial1_degree)
    polynomial2_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial1_split_3_0 (x : Point) :
    eval (splitRaw 3 0 polynomial1) x = eval polynomial47 x :=
  eval_eq_of_pack (splitRaw 3 0 polynomial1) polynomial47
    (splitRaw_homogeneous polynomial1 3 0 (by decide) polynomial1_degree)
    polynomial47_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial1_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial1 x := by
  exact splitRaw_nonnegative 0 3 (by decide) polynomial1
    (summed_exponents_le_five polynomial1_degree (by decide))
    (summed_exponents_le_five polynomial1_degree (by decide))
    (fun z hz => (polynomial1_split_0_3 z).symm ▸ polynomial2_nonnegative z hz)
    (fun z hz => (polynomial1_split_3_0 z).symm ▸ polynomial47_nonnegative z hz) x hx


private noncomputable def polynomial60 : Polynomial := [
  ((0, 0, 0, 0, 5), 9581895680000000000),
  ((0, 0, 0, 1, 4), 34874939702400000000),
  ((0, 0, 0, 2, 3), 59217591702624000000),
  ((0, 0, 0, 3, 2), 48555702845874560000),
  ((0, 0, 0, 4, 1), 21555508641843750400),
  ((0, 0, 0, 5, 0), 4036366146155593504),
  ((0, 0, 1, 0, 4), 21840401004800000000),
  ((0, 0, 1, 1, 3), 73720718854848000000),
  ((0, 0, 1, 2, 2), 86589668992023680000),
  ((0, 0, 1, 3, 1), 50323983456975001600),
  ((0, 0, 1, 4, 0), 11663004033177967520),
  ((0, 0, 2, 0, 3), 30039916845248000000),
  ((0, 0, 2, 1, 2), 70981320445495680000),
  ((0, 0, 2, 2, 1), 62902534798934502400),
  ((0, 0, 2, 3, 0), 19583111084179935040),
  ((0, 0, 3, 0, 2), 17280963451749120000),
  ((0, 0, 3, 1, 1), 29973961219124121600),
  ((0, 0, 3, 2, 0), 13683590227430495040),
  ((0, 0, 4, 0, 1), 6346498883687500800),
  ((0, 0, 4, 1, 0), 5576340972621717920),
  ((0, 0, 5, 0, 0), 961236612311187008),
  ((0, 1, 0, 0, 4), 8805862307200000000),
  ((0, 1, 0, 1, 3), 29006254304448000000),
  ((0, 1, 0, 2, 2), 27512229446423680000),
  ((0, 1, 0, 3, 1), 14425932346575001600),
  ((0, 1, 0, 4, 0), 3144177335577967520),
  ((0, 1, 1, 0, 3), 22789059380096000000),
  ((0, 1, 1, 1, 2), 45107400839791360000),
  ((0, 1, 1, 2, 1), 38690712746669004800),
  ((0, 1, 1, 3, 0), 11794763057959870080),
  ((0, 1, 2, 0, 2), 10923811769647360000),
  ((0, 1, 2, 1, 1), 17356356246172364800),
  ((0, 1, 2, 2, 0), 7123086016691485120),
  ((0, 1, 3, 0, 1), 4288362984350003200),
  ((0, 1, 3, 1, 0), 2740654220086871680),
  ((0, 1, 4, 0, 0), 298236363955935040),
  ((0, 2, 0, 0, 3), 8285932227872000000),
  ((0, 2, 0, 1, 2), 17595171393367680000),
  ((0, 2, 0, 2, 1), 17051814226806502400),
  ((0, 2, 0, 3, 0), 5506408386803935040),
  ((0, 2, 1, 0, 2), 10332546103119360000),
  ((0, 2, 1, 1, 1), 21287134353116364800),
  ((0, 2, 1, 2, 0), 10153403070163485120),
  ((0, 2, 2, 0, 1), 10954588249997004800),
  ((0, 2, 2, 1, 0), 9694895823602307520),
  ((0, 2, 3, 0, 0), 2811734465735870080),
  ((0, 3, 0, 0, 2), 1023306937623680000),
  ((0, 3, 0, 1, 1), 2823546750873241600),
  ((0, 3, 0, 2, 0), 1262526993305055040),
  ((0, 3, 1, 0, 1), 3600479626499123200),
  ((0, 3, 1, 1, 0), 2822021422235991680),
  ((0, 3, 2, 0, 0), 1021781608986430080),
  ((0, 4, 0, 0, 1), 1094353125531251200),
  ((0, 4, 0, 1, 0), 779747214465468320),
  ((0, 4, 1, 0, 0), 465141303399685440),
  ((0, 5, 0, 0, 0), 30107078466780512),
  ((1, 0, 0, 0, 4), 21840401004800000000),
  ((1, 0, 0, 1, 3), 61895774281824000000),
  ((1, 0, 0, 2, 2), 73043782504347840000),
  ((1, 0, 0, 3, 1), 37819643463962060800),
  ((1, 0, 0, 4, 0), 8090429639910858960),
  ((1, 0, 1, 0, 3), 36429944544448000000),
  ((1, 0, 1, 1, 2), 84707158676567680000),
  ((1, 0, 1, 2, 1), 62377846939758182400),
  ((1, 0, 1, 3, 0), 17373643702267435840),
  ((1, 0, 2, 0, 2), 30062241859895680000),
  ((1, 0, 2, 1, 1), 43376734862981862400),
  ((1, 0, 2, 2, 0), 18048968075012993760),
  ((1, 0, 3, 0, 1), 8876328668724121600),
  ((1, 0, 3, 1, 0), 6574952884405496640),
  ((1, 0, 4, 0, 0), 1068394275021717920),
  ((1, 1, 0, 0, 3), 10964114807072000000),
  ((1, 1, 0, 1, 2), 23326752344439680000),
  ((1, 1, 0, 2, 1), 11296763487630182400),
  ((1, 1, 0, 3, 0), 2385568844891435840),
  ((1, 1, 1, 0, 2), 13761160267663360000),
  ((1, 1, 1, 1, 1), 13437372581707724800),
  ((1, 1, 1, 2, 0), 5141130457897987520),
  ((1, 1, 2, 0, 1), -323787685955635200),
  ((1, 1, 2, 1, 0), -1763856158911510080),
  ((1, 1, 3, 0, 0), -1067974877289128320),
  ((1, 2, 0, 0, 2), 2097784095443520000),
  ((1, 2, 0, 1, 1), 2140609094077542400),
  ((1, 2, 0, 2, 0), 1562777190560833760),
  ((1, 2, 1, 0, 1), 85649997268044800),
  ((1, 2, 1, 1, 0), 1149330644312169920),
  ((1, 2, 2, 0, 0), 1106505645678147520),
  ((1, 3, 0, 0, 1), -656436366513817600),
  ((1, 3, 0, 1, 0), -275631030832442560),
  ((1, 3, 1, 0, 0), 105174304848932480),
  ((1, 4, 0, 0, 0), 121494910132576880),
  ((2, 0, 0, 0, 3), 18214972272224000000),
  ((2, 0, 0, 1, 2), 36908417214445920000),
  ((2, 0, 0, 2, 1), 26575811261049465600),
  ((2, 0, 0, 3, 0), 6304284362869374160),
  ((2, 0, 1, 0, 2), 19171917612219840000),
  ((2, 0, 1, 1, 1), 27383898197646771200),
  ((2, 0, 1, 2, 0), 9140542926382042480),
  ((2, 0, 2, 0, 1), 8211980585426931200),
  ((2, 0, 2, 1, 0), 5031040972985588080),
  ((2, 0, 3, 0, 0), 616700453514748320),
  ((2, 1, 0, 0, 2), 1435418009993760000),
  ((2, 1, 0, 1, 1), 1616173873194611200),
  ((2, 1, 0, 2, 0), -631767235844037520),
  ((2, 1, 1, 0, 1), 361511726401702400),
  ((2, 1, 1, 1, 0), -103663498480983840),
  ((2, 1, 2, 0, 0), -284419361681835040),
  ((2, 2, 0, 0, 1), -446575210195603200),
  ((2, 2, 0, 1, 0), 528103737363053680),
  ((2, 2, 1, 0, 0), 1502782684921710560),
  ((2, 3, 0, 0, 0), 825820544160122480),
  ((3, 0, 0, 0, 2), 6390639204073280000),
  ((3, 0, 0, 1, 1), 8277547329605715200),
  ((3, 0, 0, 2, 0), 2695288977163224680),
  ((3, 0, 1, 0, 1), 3773816251064870400),
  ((3, 0, 1, 1, 0), 2852414875785604560),
  ((3, 0, 2, 0, 0), 965506750253169360),
  ((3, 1, 0, 0, 1), -729914827475974400),
  ((3, 1, 0, 1, 0), 314251797244759760),
  ((3, 1, 1, 0, 0), 1358418421965493920),
  ((3, 2, 0, 0, 0), 1201292523343114040),
  ((4, 0, 0, 0, 1), 943454062766217600),
  ((4, 0, 0, 1, 0), 756704506038703770),
  ((4, 0, 1, 0, 0), 569954949311189940),
  ((4, 1, 0, 0, 0), 383205392583676110),
  ((5, 0, 0, 0, 0), 113990989862237988)
]


private theorem polynomial60_degree : ∀ t ∈ polynomial60, degree t.1 = 5 := by decide +kernel

private noncomputable def polynomial61 : Polynomial := [
  ((0, 0, 0, 0, 5), 306620661760000000000),
  ((0, 0, 0, 1, 4), 1115998070476800000000),
  ((0, 0, 0, 2, 3), 1894962934483968000000),
  ((0, 0, 0, 3, 2), 1553782491067985920000),
  ((0, 0, 0, 4, 1), 689776276539000012800),
  ((0, 0, 0, 5, 0), 129163716676978992128),
  ((0, 0, 1, 0, 4), 698892832153600000000),
  ((0, 0, 1, 1, 3), 2359063003355136000000),
  ((0, 0, 1, 2, 2), 2770869407744757760000),
  ((0, 0, 1, 3, 1), 1610367470623200051200),
  ((0, 0, 1, 4, 0), 373216129061694960640),
  ((0, 0, 2, 0, 3), 961277339047936000000),
  ((0, 0, 2, 1, 2), 2271402254255861760000),
  ((0, 0, 2, 2, 1), 2012881113565904076800),
  ((0, 0, 2, 3, 0), 626659554693757921280),
  ((0, 0, 3, 0, 2), 552990830455971840000),
  ((0, 0, 3, 1, 1), 959166759011971891200),
  ((0, 0, 3, 2, 0), 437874887277775841280),
  ((0, 0, 4, 0, 1), 203087964278000025600),
  ((0, 0, 4, 1, 0), 178442911123894973440),
  ((0, 0, 5, 0, 0), 30759571593957984256),
  ((0, 1, 0, 0, 4), 490340212992000000000),
  ((0, 1, 0, 1, 3), 1454432457380352000000),
  ((0, 1, 0, 2, 2), 1608896191212344320000),
  ((0, 1, 0, 3, 1), 835929212968592998400),
  ((0, 1, 0, 4, 0), 179753711607821223680),
  ((0, 1, 1, 0, 3), 947504062792704000000),
  ((0, 1, 1, 1, 2), 2077032952261744640000),
  ((0, 1, 1, 2, 1), 1617096954982834995200),
  ((0, 1, 1, 3, 0), 466694508163636894720),
  ((0, 1, 2, 0, 2), 655776858072688640000),
  ((0, 1, 2, 1, 1), 971729457746467635200),
  ((0, 1, 2, 2, 0), 402752865467271662080),
  ((0, 1, 3, 0, 1), 210635066449185996800),
  ((0, 1, 3, 1, 0), 149049713671877893120),
  ((0, 1, 4, 0, 0), 21866090223642447360),
  ((0, 2, 0, 0, 3), 299720154457344000000),
  ((0, 2, 0, 1, 2), 622642727618026240000),
  ((0, 2, 0, 2, 1), 439395111803889203200),
  ((0, 2, 0, 3, 0), 113570092756517960320),
  ((0, 2, 1, 0, 2), 346124991864020480000),
  ((0, 2, 1, 1, 1), 496867241059766886400),
  ((0, 2, 1, 2, 0), 195480611635548120960),
  ((0, 2, 2, 0, 1), 150742249195746406400),
  ((0, 2, 2, 1, 0), 103696645101411084160),
  ((0, 2, 3, 0, 0), 18883680335691920640),
  ((0, 3, 0, 0, 2), 43788592988536960000),
  ((0, 3, 0, 1, 1), 59431508191004441600),
  ((0, 3, 0, 2, 0), 19555303700740303840),
  ((0, 3, 1, 0, 1), 31285830404934963200),
  ((0, 3, 1, 1, 0), 26880413775411129280),
  ((0, 3, 2, 0, 0), 11237498572943647680),
  ((0, 4, 0, 0, 1), 409761568224147200),
  ((0, 4, 0, 1, 0), 4206352448559085940),
  ((0, 4, 1, 0, 0), 8002943328894024680),
  ((0, 5, 0, 0, 0), 2675911438548508010),
  ((1, 0, 0, 0, 4), 698892832153600000000),
  ((1, 0, 0, 1, 3), 1980664777018368000000),
  ((1, 0, 0, 2, 2), 2337401040139130880000),
  ((1, 0, 0, 3, 1), 1210228590846785945600),
  ((1, 0, 0, 4, 0), 258893748477147486720),
  ((1, 0, 1, 0, 3), 1165758225422336000000),
  ((1, 0, 1, 1, 2), 2710629077650165760000),
  ((1, 0, 1, 2, 1), 1996091102072261836800),
  ((1, 0, 1, 3, 0), 555956598472557946880),
  ((1, 0, 2, 0, 2), 961991739516661760000),
  ((1, 0, 2, 1, 1), 1388055515615419596800),
  ((1, 0, 2, 2, 0), 577566978400415800320),
  ((1, 0, 3, 0, 1), 284042517399171891200),
  ((1, 0, 3, 1, 0), 210398492300975892480),
  ((1, 0, 4, 0, 0), 34188616800694973440),
  ((1, 1, 0, 0, 3), 758304949624320000000),
  ((1, 1, 0, 1, 2), 1554297388373304320000),
  ((1, 1, 0, 2, 1), 1031174176155665817600),
  ((1, 1, 0, 3, 0), 239906201130082946560),
  ((1, 1, 1, 0, 2), 833679927873648640000),
  ((1, 1, 1, 1, 1), 1091282703632020275200),
  ((1, 1, 1, 2, 0), 374755460970593159680),
  ((1, 1, 2, 0, 1), 257602775758371635200),
  ((1, 1, 2, 1, 0), 132771612592954657280),
  ((1, 1, 3, 0, 0), 2646816475845893120),
  ((1, 2, 0, 0, 2), 193124301821207040000),
  ((1, 2, 0, 1, 1), 241644790634271283200),
  ((1, 2, 0, 2, 0), 67080877202899462080),
  ((1, 2, 1, 0, 1), 97040977626128486400),
  ((1, 2, 1, 1, 0), 75993986197656127360),
  ((1, 2, 2, 0, 0), 27473497384591884160),
  ((1, 3, 0, 0, 1), 137939926927692800),
  ((1, 3, 0, 1, 0), 19000599439131036640),
  ((1, 3, 1, 0, 0), 37863258951334380480),
  ((1, 4, 0, 0, 0), 14959580176256116680),
  ((2, 0, 0, 0, 3), 582879112711168000000),
  ((2, 0, 0, 1, 2), 1181069350862269440000),
  ((2, 0, 0, 2, 1), 850425960353582899200),
  ((2, 0, 0, 3, 0), 201737099611819973120),
  ((2, 0, 1, 0, 2), 613501363591034880000),
  ((2, 0, 1, 1, 1), 876284742324696678400),
  ((2, 0, 1, 2, 0), 292497373644225359360),
  ((2, 0, 2, 0, 1), 262783378733661798400),
  ((2, 0, 2, 1, 0), 160993311135538818560),
  ((2, 0, 3, 0, 0), 19734414512471946240),
  ((2, 1, 0, 0, 2), 329717369955417600000),
  ((2, 1, 0, 1, 1), 423181053792188108800),
  ((2, 1, 0, 2, 0), 119265595130330184320),
  ((2, 1, 1, 0, 1), 186927367673541017600),
  ((2, 1, 1, 1, 0), 135257298062013277440),
  ((2, 1, 2, 0, 0), 41793614225242768640),
  ((2, 2, 0, 0, 1), 24195237471790233600),
  ((2, 2, 0, 1, 0), 48088689322636444640),
  ((2, 2, 1, 0, 0), 71982141173482655680),
  ((2, 3, 0, 0, 0), 31475361473255604560),
  ((3, 0, 0, 0, 2), 204500454530344960000),
  ((3, 0, 0, 1, 1), 264881514547382886400),
  ((3, 0, 0, 2, 0), 86249247269223189760),
  ((3, 0, 1, 0, 1), 120762120034075852800),
  ((3, 0, 1, 1, 0), 91277276025139345920),
  ((3, 0, 2, 0, 0), 30896216008101419520),
  ((3, 1, 0, 0, 1), 48702422777422336000),
  ((3, 1, 0, 1, 0), 53457117142393197440),
  ((3, 1, 1, 0, 0), 58211811507364058880),
  ((3, 2, 0, 0, 0), 30992191938401586880),
  ((4, 0, 0, 0, 1), 30190530008518963200),
  ((4, 0, 0, 1, 0), 24214544193238520640),
  ((4, 0, 1, 0, 0), 18238558377958078080),
  ((4, 1, 0, 0, 0), 15250565470317856800),
  ((5, 0, 0, 0, 0), 3647711675591615616)
]


private theorem polynomial61_degree : ∀ t ∈ polynomial61, degree t.1 = 5 := by decide +kernel

private theorem polynomial61_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial61 x :=
  eval_nonnegative polynomial61 (by decide +kernel) x hx


private noncomputable def polynomial62 : Polynomial := [
  ((0, 0, 0, 0, 5), 306620661760000000000),
  ((0, 0, 0, 1, 4), 1115998070476800000000),
  ((0, 0, 0, 2, 3), 1894962934483968000000),
  ((0, 0, 0, 3, 2), 1553782491067985920000),
  ((0, 0, 0, 4, 1), 689776276539000012800),
  ((0, 0, 0, 5, 0), 129163716676978992128),
  ((0, 0, 1, 0, 4), 698892832153600000000),
  ((0, 0, 1, 1, 3), 2359063003355136000000),
  ((0, 0, 1, 2, 2), 2770869407744757760000),
  ((0, 0, 1, 3, 1), 1610367470623200051200),
  ((0, 0, 1, 4, 0), 373216129061694960640),
  ((0, 0, 2, 0, 3), 961277339047936000000),
  ((0, 0, 2, 1, 2), 2271402254255861760000),
  ((0, 0, 2, 2, 1), 2012881113565904076800),
  ((0, 0, 2, 3, 0), 626659554693757921280),
  ((0, 0, 3, 0, 2), 552990830455971840000),
  ((0, 0, 3, 1, 1), 959166759011971891200),
  ((0, 0, 3, 2, 0), 437874887277775841280),
  ((0, 0, 4, 0, 1), 203087964278000025600),
  ((0, 0, 4, 1, 0), 178442911123894973440),
  ((0, 0, 5, 0, 0), 30759571593957984256),
  ((0, 1, 0, 0, 4), 281787593830400000000),
  ((0, 1, 0, 1, 3), 928200137742336000000),
  ((0, 1, 0, 2, 2), 880391342285557760000),
  ((0, 1, 0, 3, 1), 461629835090400051200),
  ((0, 1, 0, 4, 0), 100613674738494960640),
  ((0, 1, 1, 0, 3), 729249900163072000000),
  ((0, 1, 1, 1, 2), 1443436826873323520000),
  ((0, 1, 1, 2, 1), 1238102807893408153600),
  ((0, 1, 1, 3, 0), 377432417854715842560),
  ((0, 1, 2, 0, 2), 349561976628715520000),
  ((0, 1, 2, 1, 1), 555403399877515673600),
  ((0, 1, 2, 2, 0), 227938752534127523840),
  ((0, 1, 3, 0, 1), 137227615499200102400),
  ((0, 1, 3, 1, 0), 87700935042779893760),
  ((0, 1, 4, 0, 0), 9543563646589921280),
  ((0, 2, 0, 0, 3), 265149831291904000000),
  ((0, 2, 0, 1, 2), 563045484587765760000),
  ((0, 2, 0, 2, 1), 545658055257808076800),
  ((0, 2, 0, 3, 0), 176205068377725921280),
  ((0, 2, 1, 0, 2), 330641475299819520000),
  ((0, 2, 1, 1, 1), 681188299299723673600),
  ((0, 2, 1, 2, 0), 324908898245231523840),
  ((0, 2, 2, 0, 1), 350546823999904153600),
  ((0, 2, 2, 1, 0), 310236666355273840640),
  ((0, 2, 3, 0, 0), 89975502903547842560),
  ((0, 3, 0, 0, 2), 32745822003957760000),
  ((0, 3, 0, 1, 1), 90353496027943731200),
  ((0, 3, 0, 2, 0), 40400863785761761280),
  ((0, 3, 1, 0, 1), 115215348047971942400),
  ((0, 3, 1, 1, 0), 90304685511551733760),
  ((0, 3, 2, 0, 0), 32697011487565762560),
  ((0, 4, 0, 0, 1), 35019300017000038400),
  ((0, 4, 0, 1, 0), 24951910862894986240),
  ((0, 4, 1, 0, 0), 14884521708789934080),
  ((0, 5, 0, 0, 0), 963426510936976384),
  ((1, 0, 0, 0, 4), 490340212992000000000),
  ((1, 0, 0, 1, 3), 1454432457380352000000),
  ((1, 0, 0, 2, 2), 1608896191212344320000),
  ((1, 0, 0, 3, 1), 835929212968592998400),
  ((1, 0, 0, 4, 0), 179753711607821223680),
  ((1, 0, 1, 0, 3), 947504062792704000000),
  ((1, 0, 1, 1, 2), 2077032952261744640000),
  ((1, 0, 1, 2, 1), 1617096954982834995200),
  ((1, 0, 1, 3, 0), 466694508163636894720),
  ((1, 0, 2, 0, 2), 655776858072688640000),
  ((1, 0, 2, 1, 1), 971729457746467635200),
  ((1, 0, 2, 2, 0), 402752865467271662080),
  ((1, 0, 3, 0, 1), 210635066449185996800),
  ((1, 0, 3, 1, 0), 149049713671877893120),
  ((1, 0, 4, 0, 0), 21866090223642447360),
  ((1, 1, 0, 0, 3), 440575668205056000000),
  ((1, 1, 0, 1, 2), 936273522098800640000),
  ((1, 1, 0, 2, 1), 726406271059890995200),
  ((1, 1, 0, 3, 0), 214374169895988894720),
  ((1, 1, 1, 0, 2), 550820039582433280000),
  ((1, 1, 1, 1, 1), 896186260607047270400),
  ((1, 1, 1, 2, 0), 407166985571599324160),
  ((1, 1, 2, 0, 1), 345366221024613990400),
  ((1, 1, 2, 1, 0), 282014967812689679360),
  ((1, 1, 3, 0, 0), 72887904866921789440),
  ((1, 2, 0, 0, 2), 82683278533032960000),
  ((1, 2, 0, 1, 1), 169779989547156275200),
  ((1, 2, 0, 2, 0), 85605730727615982080),
  ((1, 2, 1, 0, 1), 174193422028246630400),
  ((1, 2, 1, 1, 0), 153846318576322319360),
  ((1, 2, 2, 0, 0), 66749607562199004160),
  ((1, 3, 0, 0, 1), 59535618169778995200),
  ((1, 3, 0, 1, 0), 45493725232470891520),
  ((1, 3, 1, 0, 0), 31451832295162787840),
  ((1, 4, 0, 0, 0), 4352484839463671040),
  ((2, 0, 0, 0, 3), 299720154457344000000),
  ((2, 0, 0, 1, 2), 622642727618026240000),
  ((2, 0, 0, 2, 1), 439395111803889203200),
  ((2, 0, 0, 3, 0), 113570092756517960320),
  ((2, 0, 1, 0, 2), 346124991864020480000),
  ((2, 0, 1, 1, 1), 496867241059766886400),
  ((2, 0, 1, 2, 0), 195480611635548120960),
  ((2, 0, 2, 0, 1), 150742249195746406400),
  ((2, 0, 2, 1, 0), 103696645101411084160),
  ((2, 0, 3, 0, 0), 18883680335691920640),
  ((2, 1, 0, 0, 2), 69607256110014720000),
  ((2, 1, 0, 1, 1), 114944258511755366400),
  ((2, 1, 0, 2, 0), 50250945001542360960),
  ((2, 1, 1, 0, 1), 90674004803481292800),
  ((2, 1, 1, 1, 0), 85288496454810648320),
  ((2, 1, 2, 0, 0), 39951494053070001920),
  ((2, 2, 0, 0, 1), 33201875547603609600),
  ((2, 2, 0, 1, 0), 35037551453268287360),
  ((2, 2, 1, 0, 0), 36873227358932965120),
  ((2, 3, 0, 0, 0), 12902967754865880960),
  ((3, 0, 0, 0, 2), 43788592988536960000),
  ((3, 0, 0, 1, 1), 59431508191004441600),
  ((3, 0, 0, 2, 0), 19555303700740303840),
  ((3, 0, 1, 0, 1), 31285830404934963200),
  ((3, 0, 1, 1, 0), 26880413775411129280),
  ((3, 0, 2, 0, 0), 11237498572943647680),
  ((3, 1, 0, 0, 1), 3140152618865484800),
  ((3, 1, 0, 1, 0), 14650220149341650880),
  ((3, 1, 1, 0, 0), 26160287679817816960),
  ((3, 2, 0, 0, 0), 18835177605146991520),
  ((4, 0, 0, 0, 1), 409761568224147200),
  ((4, 0, 0, 1, 0), 4206352448559085940),
  ((4, 0, 1, 0, 0), 8002943328894024680),
  ((4, 1, 0, 0, 0), 11799534209228963420),
  ((5, 0, 0, 0, 0), 2675911438548508010)
]


private theorem polynomial62_degree : ∀ t ∈ polynomial62, degree t.1 = 5 := by decide +kernel

private theorem polynomial62_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial62 x :=
  eval_nonnegative polynomial62 (by decide +kernel) x hx


private theorem polynomial60_split_0_1 (x : Point) :
    eval (splitRaw 0 1 polynomial60) x = eval polynomial61 x :=
  eval_eq_of_pack (splitRaw 0 1 polynomial60) polynomial61
    (splitRaw_homogeneous polynomial60 0 1 (by decide) polynomial60_degree)
    polynomial61_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial60_split_1_0 (x : Point) :
    eval (splitRaw 1 0 polynomial60) x = eval polynomial62 x :=
  eval_eq_of_pack (splitRaw 1 0 polynomial60) polynomial62
    (splitRaw_homogeneous polynomial60 1 0 (by decide) polynomial60_degree)
    polynomial62_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial60_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial60 x := by
  exact splitRaw_nonnegative 0 1 (by decide) polynomial60
    (summed_exponents_le_five polynomial60_degree (by decide))
    (summed_exponents_le_five polynomial60_degree (by decide))
    (fun z hz => (polynomial60_split_0_1 z).symm ▸ polynomial61_nonnegative z hz)
    (fun z hz => (polynomial60_split_1_0 z).symm ▸ polynomial62_nonnegative z hz) x hx


private theorem polynomial0_split_0_4 (x : Point) :
    eval (splitRaw 0 4 polynomial0) x = eval polynomial1 x :=
  eval_eq_of_pack (splitRaw 0 4 polynomial0) polynomial1
    (splitRaw_homogeneous polynomial0 0 4 (by decide) polynomial0_degree)
    polynomial1_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial0_split_4_0 (x : Point) :
    eval (splitRaw 4 0 polynomial0) x = eval polynomial60 x :=
  eval_eq_of_pack (splitRaw 4 0 polynomial0) polynomial60
    (splitRaw_homogeneous polynomial0 4 0 (by decide) polynomial0_degree)
    polynomial60_degree (by decide +kernel) (by decide +kernel) x


private theorem polynomial0_nonnegative (x : Point) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval polynomial0 x := by
  exact splitRaw_nonnegative 0 4 (by decide) polynomial0
    (summed_exponents_le_five polynomial0_degree (by decide))
    (summed_exponents_le_five polynomial0_degree (by decide))
    (fun z hz => (polynomial0_split_0_4 z).symm ▸ polynomial1_nonnegative z hz)
    (fun z hz => (polynomial0_split_4_0 z).symm ▸ polynomial60_nonnegative z hz) x hx


end SimplexCertificate

namespace SimplexCertificate

#check polynomial0_nonnegative

private noncomputable def majorHomogeneous (s c : ℝ) : ℝ :=
  (131550023 / 1000000) * s ^ 5 + (-472486271 / 500000) * c * s ^ 4 +
  (2712544477 / 1000000) * c ^ 2 * s ^ 3 + (-970588931 / 250000) * c ^ 3 * s ^ 2 +
  (2760056463 / 1000000) * c ^ 4 * s + (-774046303 / 1000000) * c ^ 5

private noncomputable def residualHomogeneous (s a b c d : ℝ) : ℝ :=
  let total := a + b + c + d
  let squares := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  let weighted := 59 / 100 * total * s + 41 / 100 * squares
  (2889 / 1000) * s ^ 5 -
    (majorHomogeneous s ((41 * a + 59 * s) / 100) +
      majorHomogeneous s ((41 * b + 59 * s) / 100) +
      majorHomogeneous s ((41 * c + 59 * s) / 100) +
      majorHomogeneous s ((41 * d + 59 * s) / 100)) -
    ((5 / 2) * s + 17 / 100 * total) *
      ((squares + total ^ 2) * s ^ 2 - 2 * weighted ^ 2)

private noncomputable def residual (major : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  let total := xs.sum
  let squares := (xs.map (· ^ 2)).sum
  let weighted := 59 / 100 * total + 41 / 100 * squares
  (2889 / 1000) - (xs.map (fun x => major ((41 * x + 59) / 100))).sum -
    (5 / 2 + 17 / 100 * total) * (squares + total ^ 2 - 2 * weighted ^ 2)

private theorem residual_perm (major : ℝ → ℝ) {xs ys : List ℝ} (h : xs.Perm ys) :
    residual major xs = residual major ys := by
  unfold residual
  rw [h.sum_eq, (h.map (· ^ 2)).sum_eq, (h.map (fun x => major ((41 * x + 59) / 100))).sum_eq]

private theorem root_eval (w : Point) :
    eval polynomial0 w =
      10000000000000000 *
        residualHomogeneous (w 0 + w 1 + w 2 + w 3 + w 4)
          (w 4) (w 3 + w 4) (w 2 + w 3 + w 4) (w 1 + w 2 + w 3 + w 4) := by
  simp only [eval, polynomial0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termValue, monomial, Fin.prod_univ_five]
  dsimp [Powers.get, residualHomogeneous, majorHomogeneous]
  push_cast
  ring

#check SimplexCertificate.root_eval

private theorem residual_of_sorted (major : ℝ → ℝ)
    (hm : ∀ c, major c = majorHomogeneous 1 c)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    0 ≤ residual major [a, b, c, d] := by
  let w : Point := ![1 - d, d - c, c - b, b - a, a]
  have hw (i : Vertex) : 0 ≤ w i := by
    fin_cases i
    · exact sub_nonneg.mpr hd
    · exact sub_nonneg.mpr hcd
    · exact sub_nonneg.mpr hbc
    · exact sub_nonneg.mpr hab
    · exact ha
  have hn := polynomial0_nonnegative w hw
  have hS : w 0 + w 1 + w 2 + w 3 + w 4 = 1 := by dsimp [w]; ring
  have hA : w 4 = a := rfl
  have hB : w 3 + w 4 = b := by dsimp [w]; ring
  have hC : w 2 + w 3 + w 4 = c := by dsimp [w]; ring
  have hD : w 1 + w 2 + w 3 + w 4 = d := by dsimp [w]; ring
  rw [root_eval, hS, hD, hC, hB, hA] at hn
  have h : residualHomogeneous 1 a b c d = residual major [a, b, c, d] := by
    simp only [residualHomogeneous, residual, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_pow, mul_one, add_zero, hm]
    ring
  rw [h] at hn
  exact nonneg_of_mul_nonneg_right hn (by norm_num)

private theorem residual_of_box (major : ℝ → ℝ)
    (hm : ∀ c, major c = majorHomogeneous 1 c) (xs : List ℝ) (hlen : xs.length = 4)
    (hlo : ∀ x ∈ xs, 0 ≤ x) (hhi : ∀ x ∈ xs, x ≤ 1) :
    0 ≤ residual major xs := by
  classical
  let sorted := xs.mergeSort (· ≤ ·)
  have hperm : sorted.Perm xs := List.mergeSort_perm _ _
  have hslen : sorted.length = 4 := hperm.length_eq.trans hlen
  obtain ⟨a, b, c, d, he⟩ := List.length_eq_four.mp hslen
  have hs : List.Pairwise (· ≤ ·) sorted := (List.sortedLE_mergeSort (l := xs)).pairwise
  rw [he] at hs hperm
  obtain ⟨hA, hBCD⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, hCD⟩ := List.pairwise_cons.mp hBCD
  have hab : a ≤ b := hA b (by simp)
  have hbc : b ≤ c := hB c (by simp)
  have hcd : c ≤ d := (List.pairwise_cons.mp hCD).1 d (by simp)
  rw [← residual_perm major hperm]
  exact residual_of_sorted major hm a b c d (hlo a (hperm.mem_iff.mp List.mem_cons_self))
    hab hbc hcd (hhi d (hperm.mem_iff.mp (by simp)))

end SimplexCertificate

section

set_option linter.style.header false

/-!
# The Delsarte machinery on `S²`, and Musin's polynomial

Mathlib has no spherical harmonics, no positive-definite kernels on `S²` and no Gegenbauer
family, so they are built here from scratch. The rungs `pd_one` … `pd_five` and `pd_nine` are
the positivity facts `ΣΣ P_k(⟨u,v⟩) ≥ 0`, and `lp_bound` turns them into a cardinality bound.
`card_le_thirteen` is the result of the linear-programming method alone: **at most thirteen**.

**No linear-programming certificate reaches twelve.** The LP optimum is about `13.16` at every
degree (`scripts/delsarte_lp.py`), and degrees 6, 7 and 8 have the same optimum as degree 5,
which is why `pd_nine` is needed. Closing the last unit needs Musin's cap extension:

* `musinF` — Musin's degree-9 polynomial, with `musin_lemma2` giving `N² ≤ ΣΣ f`;
* `musin_f_nonpos` — `f ≤ 0` on `[−59/100, 1/2]`, by a Markov–Lukács certificate;
* `musinF_le_antipode` — `f ≤ f(−1)` on the far cap;
* `musin_h_zero`, `musin_h_one` — the first two cases of Musin's Lemma 3.

`KissingNumber/Musin.lean` supplies the rest: `cap_card_le_four` (at most four points in the
cap, by direction counting rather than spherical trigonometry), `cap_copositive` (the sign-free
cap condition), the remaining `h_m`, and the assembly `kissingBound3`.
-/
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000

namespace Kissing3D

open Finset

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A hard-core configuration in space: no two particles closer than `1`. -/
def HardCore (X : Finset E3) : Prop :=
  ∀ z ∈ X, ∀ w ∈ X, z ≠ w → 1 ≤ dist z w

open scoped Classical in
/-- The particles bonded to `z`. -/
noncomputable def neighbors (X : Finset E3) (z : E3) : Finset E3 :=
  X.filter (fun w => dist z w = 1)

/-- Twice the contact number. -/
noncomputable def contactCount (X : Finset E3) : ℕ := ∑ z ∈ X, (neighbors X z).card

/-- **The hypothesis this file is conditional on**: the kissing number of `ℝ³` is at most 12.

True (Schütte–van der Waerden 1953); proved in `KissingNumber/Musin.lean` as
`kissingBound3`. -/
def KissingBound3 : Prop :=
  ∀ S : Finset E3, (∀ u ∈ S, ‖u‖ = 1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) → S.card ≤ 12

/-- Given the kissing bound, no particle has more than twelve bonds. -/
theorem card_neighbors_le_twelve (hk : KissingBound3) {X : Finset E3} (hX : HardCore X)
    (z : E3) : (neighbors X z).card ≤ 12 := by
  classical
  have hinj : Set.InjOn (· - z) (neighbors X z) := fun a _ b _ h => by
    simpa using sub_left_injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine hk _ ?_ ?_
  · intro u hu
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu
    obtain ⟨w, ⟨_, hw2⟩, rfl⟩ := hu
    rw [← hw2, dist_eq_norm]
    exact norm_sub_rev w z
  · intro u hu v hv huv
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu hv
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hu
    obtain ⟨b, ⟨hb1, _⟩, rfl⟩ := hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    have hd : dist (a - z) (b - z) = dist a b := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hd]
    exact hX a ha1 b hb1 hab

/-- **The bulk bound**: a packing of `N` balls has at most `6N` contacts (`contactCount`
counts each twice). A handshake; all the content is in the kissing bound it assumes. -/
theorem contactCount_le (hk : KissingBound3) {X : Finset E3} (hX : HardCore X) :
    contactCount X ≤ 12 * X.card := by
  calc contactCount X ≤ ∑ _z ∈ X, 12 :=
        Finset.sum_le_sum fun z _ => card_neighbors_le_twelve hk hX z
    _ = 12 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Building the Delsarte machinery

`KissingBound3` has to come from somewhere. The route is Delsarte's linear-programming bound,
and computing it (`scripts/delsarte_lp.py`) shows exactly what is needed:

| Legendre degree | bound on the kissing number |
|---|---|
| 2 | infeasible |
| 3 | 24 |
| 4 | 14 |
| **5** | **13.2857 → ≤ 13** |
| 9–12 | 13.16, saturating |

`pd_nine` below is proved anyway: the LP cannot reach 12 at any degree, but Musin's cap
extension needs degree 9 specifically, and degrees 6–8 are worthless (identical LP optimum to
degree 5).

Two things follow. Degree 5 suffices for `≤ 13` — the Newton–Gregory bound. And the LP
**never** reaches 12 however high the degree goes, which is why Musin's cap extension exists.

The engine is: for unit vectors on `S²`, `∑ᵤ∑ᵥ Pₖ(⟨u,v⟩) ≥ 0` for every `k`. Each such fact
is an explicit sum of squares of the harmonic part of the `k`-th moment tensor. Below are the
skeleton and rungs `k = 1,2,3`; `k = 4,5` are the remaining work.
-/

/-- Dot product in `ℝ³`, written out so no inner-product-space instances are involved. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The moment matrix `M a b = ∑ᵤ uₐ u_b`. Its harmonic (traceless) part is what makes the
degree-2 positivity a sum of squares. -/
noncomputable def moment (S : Finset (Fin 3 → ℝ)) (a b : Fin 3) : ℝ := ∑ u ∈ S, u a * u b

/-- **Degree 1 positivity**: `∑ᵤ∑ᵥ ⟨u,v⟩ = ‖∑ᵤ u‖² ≥ 0`. -/
theorem pd_one (S : Finset (Fin 3 → ℝ)) : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, dot3 u v := by
  have h : ∑ u ∈ S, ∑ v ∈ S, dot3 u v
      = (∑ u ∈ S, u 0) ^ 2 + (∑ u ∈ S, u 1) ^ 2 + (∑ u ∈ S, u 2) ^ 2 := by
    simp only [dot3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h]; positivity

/-- The double sum of squared inner products is the squared Frobenius norm of the moment
matrix. -/
theorem sq_sum_eq_moment (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (moment S a b) ^ 2 := by
  simp only [Fin.sum_univ_three, moment, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

/-- The trace of the moment matrix is the number of unit vectors. -/
theorem trace_moment {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment S 0 0 + moment S 1 1 + moment S 2 2 = S.card := by
  simp only [moment, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun u hu => (by simpa [dot3] using hunit u hu : _ = (1:ℝ))]
  simp

/-- **Degree 2 positivity**, stated as `N² ≤ 3∑∑⟨u,v⟩²` — which is exactly
`∑∑P₂(⟨u,v⟩) ≥ 0` for `P₂(t) = (3t²−1)/2`.

The content is `‖M‖²_F ≥ (tr M)²/3` for the moment matrix: dropping the off-diagonal squares
and then applying the power-mean inequality to the diagonal. -/
theorem pd_two {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    ((S.card : ℝ)) ^ 2 ≤ 3 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 := by
  rw [sq_sum_eq_moment]
  have htr := trace_moment hunit
  have hdiag : (moment S 0 0) ^ 2 + (moment S 1 1) ^ 2 + (moment S 2 2) ^ 2
      ≤ ∑ a : Fin 3, ∑ b : Fin 3, (moment S a b) ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (moment S 0 1), sq_nonneg (moment S 0 2), sq_nonneg (moment S 1 0),
      sq_nonneg (moment S 1 2), sq_nonneg (moment S 2 0), sq_nonneg (moment S 2 1)]
  nlinarith [hdiag, htr, sq_nonneg (moment S 0 0 - moment S 1 1),
    sq_nonneg (moment S 0 0 - moment S 2 2), sq_nonneg (moment S 1 1 - moment S 2 2)]

/-! ### Degree 3

`∑∑P₃(⟨u,v⟩) ≥ 0` is `5‖T‖² ≥ 3‖V‖²` for the third moment tensor `T` and the vector sum `V`.
The sum of squares realising it is the harmonic (trace-free) part

`H a b c = T a b c − (1/5)(δ_ab V_c + δ_ac V_b + δ_bc V_a)`,

for which `‖H‖² = ‖T‖² − (3/5)‖V‖²`. Note the coefficient is `1/(d+2) = 1/5`, not `1/3`;
the crude Cauchy–Schwarz bound only gives `9‖T‖² ≥ 3‖V‖²`, which is too weak. -/

/-- The third moment tensor `T a b c = ∑ᵤ uₐ u_b u_c`. -/
noncomputable def moment3 (S : Finset (Fin 3 → ℝ)) (a b c : Fin 3) : ℝ :=
  ∑ u ∈ S, u a * u b * u c

/-- The vector sum `V a = ∑ᵤ uₐ`. -/
noncomputable def vsum (S : Finset (Fin 3 → ℝ)) (a : Fin 3) : ℝ := ∑ u ∈ S, u a

/-- The cube analogue of `sq_sum_eq_moment`. -/
theorem cube_sum_eq_moment3 (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (moment3 S a b c) ^ 2 := by
  simp only [Fin.sum_univ_three, moment3, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

/-- Contracting two indices of the third moment recovers the vector sum — this is where the
unit-length hypothesis enters. -/
theorem contract_moment3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1)
    (a : Fin 3) : moment3 S a 0 0 + moment3 S a 1 1 + moment3 S a 2 2 = vsum S a := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u a) * h

/-- The pair sum of inner products is `‖V‖²`. -/
theorem sum_eq_vsum (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, dot3 u v = (vsum S 0) ^ 2 + (vsum S 1) ^ 2 + (vsum S 2) ^ 2 := by
  simp only [dot3, vsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Any permutation of the indices leaves the third moment unchanged. -/
theorem moment3_perm {S : Finset (Fin 3 → ℝ)} {a b c a' b' c' : Fin 3}
    (h : ∀ u : Fin 3 → ℝ, u a * u b * u c = u a' * u b' * u c') :
    moment3 S a b c = moment3 S a' b' c' :=
  Finset.sum_congr rfl fun u _ => h u

/-- **Degree 3 positivity**: `3∑∑⟨u,v⟩ ≤ 5∑∑⟨u,v⟩³`, i.e. `∑∑P₃(⟨u,v⟩) ≥ 0`.

The certificate is a positive *linear* combination of the ten distinct squares of the harmonic
tensor `H = T − (1/5)(δ⊗V symmetrised)`, verified symbolically in `scripts/harmonic_sos.py`.
Because it is linear in those squares, `linarith` suffices — `nlinarith` times out, since it
forms pairwise products it does not need. The seventeen non-canonical index orders have to be
identified with their sorted representatives first. -/
theorem pd_three {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    3 * ∑ u ∈ S, ∑ v ∈ S, dot3 u v ≤ 5 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3 := by
  rw [cube_sum_eq_moment3, sum_eq_vsum]
  have c0 := contract_moment3 hunit 0
  have c1 := contract_moment3 hunit 1
  have c2 := contract_moment3 hunit 2
  simp only [Fin.sum_univ_three]
  have e1 : moment3 S 0 1 0 = moment3 S 0 0 1 := moment3_perm fun u => by ring
  have e2 : moment3 S 0 2 0 = moment3 S 0 0 2 := moment3_perm fun u => by ring
  have e3 : moment3 S 0 2 1 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e4 : moment3 S 1 0 0 = moment3 S 0 0 1 := moment3_perm fun u => by ring
  have e5 : moment3 S 1 0 1 = moment3 S 0 1 1 := moment3_perm fun u => by ring
  have e6 : moment3 S 1 0 2 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e7 : moment3 S 1 1 0 = moment3 S 0 1 1 := moment3_perm fun u => by ring
  have e8 : moment3 S 1 2 0 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e9 : moment3 S 1 2 1 = moment3 S 1 1 2 := moment3_perm fun u => by ring
  have e10 : moment3 S 2 0 0 = moment3 S 0 0 2 := moment3_perm fun u => by ring
  have e11 : moment3 S 2 0 1 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e12 : moment3 S 2 0 2 = moment3 S 0 2 2 := moment3_perm fun u => by ring
  have e13 : moment3 S 2 1 0 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e14 : moment3 S 2 1 1 = moment3 S 1 1 2 := moment3_perm fun u => by ring
  have e15 : moment3 S 2 1 2 = moment3 S 1 2 2 := moment3_perm fun u => by ring
  have e16 : moment3 S 2 2 0 = moment3 S 0 2 2 := moment3_perm fun u => by ring
  have e17 : moment3 S 2 2 1 = moment3 S 1 2 2 := moment3_perm fun u => by ring
  rw [← c0, ← c1, ← c2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  linarith [sq_nonneg (2 * moment3 S 0 0 0 - 3 * moment3 S 0 1 1 - 3 * moment3 S 0 2 2),
    sq_nonneg (4 * moment3 S 0 0 1 - moment3 S 1 1 1 - moment3 S 1 2 2),
    sq_nonneg (4 * moment3 S 0 0 2 - moment3 S 1 1 2 - moment3 S 2 2 2),
    sq_nonneg (3 * moment3 S 0 0 1 - 2 * moment3 S 1 1 1 + 3 * moment3 S 1 2 2),
    sq_nonneg (3 * moment3 S 0 0 2 + 3 * moment3 S 1 1 2 - 2 * moment3 S 2 2 2),
    sq_nonneg (moment3 S 0 0 0 + moment3 S 0 1 1 - 4 * moment3 S 0 2 2),
    sq_nonneg (moment3 S 0 0 0 - 4 * moment3 S 0 1 1 + moment3 S 0 2 2),
    sq_nonneg (moment3 S 0 0 1 + moment3 S 1 1 1 - 4 * moment3 S 1 2 2),
    sq_nonneg (moment3 S 0 0 2 - 4 * moment3 S 1 1 2 + moment3 S 2 2 2),
    sq_nonneg (moment3 S 0 1 2)]

/-! ### Degrees 4 and 5, machine-generated

Grouping index tuples by sorted representative builds the multiplicities in and removes
symmetry bookkeeping entirely — the 17 hand-written rewrites at degree 3 would have become 66
and 222. Contractions are emitted in sorted form for the same reason: stated naively they
reintroduce non-canonical orders and silently break the normalisation.

SOS certificates come from `scripts/harmonic_sos.py`, which diagonalises each quadratic form
exactly over `ℚ`. -/

theorem pow2_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 = 1 * (moment S 0 0) ^ 2 + 2 * (moment S 0 1) ^ 2 + 2 * (moment S 0 2) ^ 2 + 1 * (moment S 1 1) ^ 2 + 2 * (moment S 1 2) ^ 2 + 1 * (moment S 2 2) ^ 2 := by
  simp only [moment, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem pow3_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3 = 1 * (moment3 S 0 0 0) ^ 2 + 3 * (moment3 S 0 0 1) ^ 2 + 3 * (moment3 S 0 0 2) ^ 2 + 3 * (moment3 S 0 1 1) ^ 2 + 6 * (moment3 S 0 1 2) ^ 2 + 3 * (moment3 S 0 2 2) ^ 2 + 1 * (moment3 S 1 1 1) ^ 2 + 3 * (moment3 S 1 1 2) ^ 2 + 3 * (moment3 S 1 2 2) ^ 2 + 1 * (moment3 S 2 2 2) ^ 2 := by
  simp only [moment3, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract3_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 0 + moment3 S 0 1 1 + moment3 S 0 2 2 = vsum S 0 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0) * h

theorem contract3_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 1 + moment3 S 1 1 1 + moment3 S 1 2 2 = vsum S 1 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1) * h

theorem contract3_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 2 + moment3 S 1 1 2 + moment3 S 2 2 2 = vsum S 2 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2) * h

/-- The 4-th moment tensor. -/
noncomputable def moment4 (S : Finset (Fin 3 → ℝ)) (a : Fin 3) (b : Fin 3) (c : Fin 3) (d : Fin 3) : ℝ := ∑ u ∈ S, u a * u b * u c * u d

theorem pow4_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4 = 1 * (moment4 S 0 0 0 0) ^ 2 + 4 * (moment4 S 0 0 0 1) ^ 2 + 4 * (moment4 S 0 0 0 2) ^ 2 + 6 * (moment4 S 0 0 1 1) ^ 2 + 12 * (moment4 S 0 0 1 2) ^ 2 + 6 * (moment4 S 0 0 2 2) ^ 2 + 4 * (moment4 S 0 1 1 1) ^ 2 + 12 * (moment4 S 0 1 1 2) ^ 2 + 12 * (moment4 S 0 1 2 2) ^ 2 + 4 * (moment4 S 0 2 2 2) ^ 2 + 1 * (moment4 S 1 1 1 1) ^ 2 + 4 * (moment4 S 1 1 1 2) ^ 2 + 6 * (moment4 S 1 1 2 2) ^ 2 + 4 * (moment4 S 1 2 2 2) ^ 2 + 1 * (moment4 S 2 2 2 2) ^ 2 := by
  simp only [moment4, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract4_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 0 + moment4 S 0 0 1 1 + moment4 S 0 0 2 2 = moment S 0 0 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0) * h

theorem contract4_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 1 + moment4 S 0 1 1 1 + moment4 S 0 1 2 2 = moment S 0 1 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1) * h

theorem contract4_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 2 + moment4 S 0 1 1 2 + moment4 S 0 2 2 2 = moment S 0 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 2) * h

theorem contract4_3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 1 1 + moment4 S 1 1 1 1 + moment4 S 1 1 2 2 = moment S 1 1 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1) * h

theorem contract4_4 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 1 2 + moment4 S 1 1 1 2 + moment4 S 1 2 2 2 = moment S 1 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 2) * h

theorem contract4_5 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 2 2 + moment4 S 1 1 2 2 + moment4 S 2 2 2 2 = moment S 2 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2 * u 2) * h

/-- **Degree 4 positivity**: `∑∑P_4(⟨u,v⟩) ≥ 0`. SOS certificate: 9 squares. -/
theorem pd_four {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    30 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2
      ≤ 35 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4) + 3 * ((S.card : ℝ)) ^ 2 := by
  have htr := trace_moment hunit
  rw [pow4_sum_eq, pow2_sum_eq, ← htr]
  rw [← contract4_0 hunit]
  rw [← contract4_1 hunit]
  rw [← contract4_2 hunit]
  rw [← contract4_3 hunit]
  rw [← contract4_4 hunit]
  rw [← contract4_5 hunit]
  linarith [sq_nonneg ((moment4 S 0 0 0 0) - 3*(moment4 S 0 0 1 1) - 3*(moment4 S 0 0 2 2) + 3*(moment4 S 1 1 1 1)/8 + 3*(moment4 S 1 1 2 2)/4 + 3*(moment4 S 2 2 2 2)/8),
    sq_nonneg ((moment4 S 0 0 0 1) - 3*(moment4 S 0 1 1 1)/4 - 3*(moment4 S 0 1 2 2)/4),
    sq_nonneg ((moment4 S 0 0 0 2) - 3*(moment4 S 0 1 1 2)/4 - 3*(moment4 S 0 2 2 2)/4),
    sq_nonneg ((moment4 S 0 0 1 1) - (moment4 S 0 0 2 2) - (moment4 S 1 1 1 1)/6 + (moment4 S 2 2 2 2)/6),
    sq_nonneg ((moment4 S 0 0 1 2) - (moment4 S 1 1 1 2)/6 - (moment4 S 1 2 2 2)/6),
    sq_nonneg ((moment4 S 0 1 1 1) - 3*(moment4 S 0 1 2 2)),
    sq_nonneg ((moment4 S 0 1 1 2) - (moment4 S 0 2 2 2)/3),
    sq_nonneg ((moment4 S 1 1 1 1) - 6*(moment4 S 1 1 2 2) + (moment4 S 2 2 2 2)),
    sq_nonneg ((moment4 S 1 1 1 2) - (moment4 S 1 2 2 2))]

/-- The 5-th moment tensor. -/
noncomputable def moment5 (S : Finset (Fin 3 → ℝ)) (a : Fin 3) (b : Fin 3) (c : Fin 3) (d : Fin 3) (e : Fin 3) : ℝ := ∑ u ∈ S, u a * u b * u c * u d * u e

theorem pow5_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5 = 1 * (moment5 S 0 0 0 0 0) ^ 2 + 5 * (moment5 S 0 0 0 0 1) ^ 2 + 5 * (moment5 S 0 0 0 0 2) ^ 2 + 10 * (moment5 S 0 0 0 1 1) ^ 2 + 20 * (moment5 S 0 0 0 1 2) ^ 2 + 10 * (moment5 S 0 0 0 2 2) ^ 2 + 10 * (moment5 S 0 0 1 1 1) ^ 2 + 30 * (moment5 S 0 0 1 1 2) ^ 2 + 30 * (moment5 S 0 0 1 2 2) ^ 2 + 10 * (moment5 S 0 0 2 2 2) ^ 2 + 5 * (moment5 S 0 1 1 1 1) ^ 2 + 20 * (moment5 S 0 1 1 1 2) ^ 2 + 30 * (moment5 S 0 1 1 2 2) ^ 2 + 20 * (moment5 S 0 1 2 2 2) ^ 2 + 5 * (moment5 S 0 2 2 2 2) ^ 2 + 1 * (moment5 S 1 1 1 1 1) ^ 2 + 5 * (moment5 S 1 1 1 1 2) ^ 2 + 10 * (moment5 S 1 1 1 2 2) ^ 2 + 10 * (moment5 S 1 1 2 2 2) ^ 2 + 5 * (moment5 S 1 2 2 2 2) ^ 2 + 1 * (moment5 S 2 2 2 2 2) ^ 2 := by
  simp only [moment5, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract5_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 0 + moment5 S 0 0 0 1 1 + moment5 S 0 0 0 2 2 = moment3 S 0 0 0 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 0) * h

theorem contract5_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 1 + moment5 S 0 0 1 1 1 + moment5 S 0 0 1 2 2 = moment3 S 0 0 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 1) * h

theorem contract5_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 2 + moment5 S 0 0 1 1 2 + moment5 S 0 0 2 2 2 = moment3 S 0 0 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 2) * h

theorem contract5_3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 1 1 + moment5 S 0 1 1 1 1 + moment5 S 0 1 1 2 2 = moment3 S 0 1 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1 * u 1) * h

theorem contract5_4 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 1 2 + moment5 S 0 1 1 1 2 + moment5 S 0 1 2 2 2 = moment3 S 0 1 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1 * u 2) * h

theorem contract5_5 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 2 2 + moment5 S 0 1 1 2 2 + moment5 S 0 2 2 2 2 = moment3 S 0 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 2 * u 2) * h

theorem contract5_6 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 1 1 + moment5 S 1 1 1 1 1 + moment5 S 1 1 1 2 2 = moment3 S 1 1 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1 * u 1) * h

theorem contract5_7 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 1 2 + moment5 S 1 1 1 1 2 + moment5 S 1 1 2 2 2 = moment3 S 1 1 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1 * u 2) * h

theorem contract5_8 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 2 2 + moment5 S 1 1 1 2 2 + moment5 S 1 2 2 2 2 = moment3 S 1 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 2 * u 2) * h

theorem contract5_9 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 2 2 2 + moment5 S 1 1 2 2 2 + moment5 S 2 2 2 2 2 = moment3 S 2 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2 * u 2 * u 2) * h

/-- **Degree 5 positivity**: `∑∑P_5(⟨u,v⟩) ≥ 0`. SOS certificate: 11 squares. -/
theorem pd_five {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    70 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3
      ≤ 63 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5) + 15 * ∑ u ∈ S, ∑ v ∈ S, dot3 u v := by
  rw [pow5_sum_eq, pow3_sum_eq, sum_eq_vsum]
  rw [← contract3_0 hunit]
  rw [← contract3_1 hunit]
  rw [← contract3_2 hunit]
  rw [← contract5_0 hunit]
  rw [← contract5_1 hunit]
  rw [← contract5_2 hunit]
  rw [← contract5_3 hunit]
  rw [← contract5_4 hunit]
  rw [← contract5_5 hunit]
  rw [← contract5_6 hunit]
  rw [← contract5_7 hunit]
  rw [← contract5_8 hunit]
  rw [← contract5_9 hunit]
  linarith [sq_nonneg ((moment5 S 0 0 0 0 0) - 5*(moment5 S 0 0 0 1 1) - 5*(moment5 S 0 0 0 2 2) + 15*(moment5 S 0 1 1 1 1)/8 + 15*(moment5 S 0 1 1 2 2)/4 + 15*(moment5 S 0 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 0 1) - 3*(moment5 S 0 0 1 1 1)/2 - 3*(moment5 S 0 0 1 2 2)/2 + (moment5 S 1 1 1 1 1)/8 + (moment5 S 1 1 1 2 2)/4 + (moment5 S 1 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 0 2) - 3*(moment5 S 0 0 1 1 2)/2 - 3*(moment5 S 0 0 2 2 2)/2 + (moment5 S 1 1 1 1 2)/8 + (moment5 S 1 1 2 2 2)/4 + (moment5 S 2 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 1 1) - (moment5 S 0 0 0 2 2) - (moment5 S 0 1 1 1 1)/2 + (moment5 S 0 2 2 2 2)/2),
    sq_nonneg ((moment5 S 0 0 0 1 2) - (moment5 S 0 1 1 1 2)/2 - (moment5 S 0 1 2 2 2)/2),
    sq_nonneg ((moment5 S 0 0 1 1 1) - 3*(moment5 S 0 0 1 2 2) - (moment5 S 1 1 1 1 1)/8 + (moment5 S 1 1 1 2 2)/4 + 3*(moment5 S 1 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 1 1 2) - (moment5 S 0 0 2 2 2)/3 - (moment5 S 1 1 1 1 2)/8 - (moment5 S 1 1 2 2 2)/12 + (moment5 S 2 2 2 2 2)/24),
    sq_nonneg ((moment5 S 0 1 1 1 1) - 6*(moment5 S 0 1 1 2 2) + (moment5 S 0 2 2 2 2)),
    sq_nonneg ((moment5 S 0 1 1 1 2) - (moment5 S 0 1 2 2 2)),
    sq_nonneg ((moment5 S 1 1 1 1 1) - 10*(moment5 S 1 1 1 2 2) + 5*(moment5 S 1 2 2 2 2)),
    sq_nonneg ((moment5 S 1 1 1 1 2) - 2*(moment5 S 1 1 2 2 2) + (moment5 S 2 2 2 2 2)/5)]


/-! ### Degree 9

The one ingredient Musin's `13 → 12` argument needs beyond what is proved above.
Degrees 6, 7 and 8 are useless here: the linear program they generate has exactly the
same optimum as degree 5 (`scripts/delsarte_lp.py`), and degree 9 is the first that
clears the bar. So this is not an arbitrary jump.

Rather than the moment-tensor contractions used for degrees 3–5, this uses the
reproducing kernel of the space of harmonic polynomials directly: with `Q₁ … Q₁₉` an
orthogonal basis of the degree-9 harmonics,
`19·P₉(⟨u,v⟩) = ∑ₚ Qₚ(u)Qₚ(v)/‖Qₚ‖²`, so summing over pairs gives a sum of squares.
The basis is computed in `scripts/emit_pd9.py`. -/

/-- Harmonic basis polynomial 0 of degree 9. -/
def q9_0 (u : Fin 3 → ℝ) : ℝ := 9 * u 1 ^ 8*u 2 - 84 * u 1 ^ 6*u 2 ^ 3 + 126 * u 1 ^ 4*u 2 ^ 5 - 36 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 1 of degree 9. -/
def q9_1 (u : Fin 3 → ℝ) : ℝ := 1 * u 1 ^ 9 - 36 * u 1 ^ 7*u 2 ^ 2 + 126 * u 1 ^ 5*u 2 ^ 4 - 84 * u 1 ^ 3*u 2 ^ 6 + 9 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 2 of degree 9. -/
def q9_2 (u : Fin 3 → ℝ) : ℝ := 1 * u 0*u 1 ^ 7*u 2 - 7 * u 0*u 1 ^ 5*u 2 ^ 3 + 7 * u 0*u 1 ^ 3*u 2 ^ 5 - 1 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 3 of degree 9. -/
def q9_3 (u : Fin 3 → ℝ) : ℝ := 1 * u 0*u 1 ^ 8 - 28 * u 0*u 1 ^ 6*u 2 ^ 2 + 70 * u 0*u 1 ^ 4*u 2 ^ 4 - 28 * u 0*u 1 ^ 2*u 2 ^ 6 + 1 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 4 of degree 9. -/
def q9_4 (u : Fin 3 → ℝ) : ℝ := 112 * u 0 ^ 2*u 1 ^ 6*u 2 - 560 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 336 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 16 * u 0 ^ 2*u 2 ^ 7 - 7 * u 1 ^ 8*u 2 + 28 * u 1 ^ 6*u 2 ^ 3 + 14 * u 1 ^ 4*u 2 ^ 5 - 20 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 5 of degree 9. -/
def q9_5 (u : Fin 3 → ℝ) : ℝ := 16 * u 0 ^ 2*u 1 ^ 7 - 336 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 + 560 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 112 * u 0 ^ 2*u 1*u 2 ^ 6 - 1 * u 1 ^ 9 + 20 * u 1 ^ 7*u 2 ^ 2 - 14 * u 1 ^ 5*u 2 ^ 4 - 28 * u 1 ^ 3*u 2 ^ 6 + 7 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 6 of degree 9. -/
def q9_6 (u : Fin 3 → ℝ) : ℝ := 42 * u 0 ^ 3*u 1 ^ 5*u 2 - 140 * u 0 ^ 3*u 1 ^ 3*u 2 ^ 3 + 42 * u 0 ^ 3*u 1*u 2 ^ 5 - 9 * u 0*u 1 ^ 7*u 2 + 21 * u 0*u 1 ^ 5*u 2 ^ 3 + 21 * u 0*u 1 ^ 3*u 2 ^ 5 - 9 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 7 of degree 9. -/
def q9_7 (u : Fin 3 → ℝ) : ℝ := 14 * u 0 ^ 3*u 1 ^ 6 - 210 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 + 210 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 14 * u 0 ^ 3*u 2 ^ 6 - 3 * u 0*u 1 ^ 8 + 42 * u 0*u 1 ^ 6*u 2 ^ 2 - 42 * u 0*u 1 ^ 2*u 2 ^ 6 + 3 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 8 of degree 9. -/
def q9_8 (u : Fin 3 → ℝ) : ℝ := 280 * u 0 ^ 4*u 1 ^ 4*u 2 - 560 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 56 * u 0 ^ 4*u 2 ^ 5 - 140 * u 0 ^ 2*u 1 ^ 6*u 2 + 140 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 252 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 28 * u 0 ^ 2*u 2 ^ 7 + 5 * u 1 ^ 8*u 2 - 14 * u 1 ^ 4*u 2 ^ 5 - 8 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 9 of degree 9. -/
def q9_9 (u : Fin 3 → ℝ) : ℝ := 56 * u 0 ^ 4*u 1 ^ 5 - 560 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 280 * u 0 ^ 4*u 1*u 2 ^ 4 - 28 * u 0 ^ 2*u 1 ^ 7 + 252 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 + 140 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 140 * u 0 ^ 2*u 1*u 2 ^ 6 + 1 * u 1 ^ 9 - 8 * u 1 ^ 7*u 2 ^ 2 - 14 * u 1 ^ 5*u 2 ^ 4 + 5 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 10 of degree 9. -/
def q9_10 (u : Fin 3 → ℝ) : ℝ := 8 * u 0 ^ 5*u 1 ^ 3*u 2 - 8 * u 0 ^ 5*u 1*u 2 ^ 3 - 8 * u 0 ^ 3*u 1 ^ 5*u 2 + 8 * u 0 ^ 3*u 1*u 2 ^ 5 + 1 * u 0*u 1 ^ 7*u 2 + 1 * u 0*u 1 ^ 5*u 2 ^ 3 - 1 * u 0*u 1 ^ 3*u 2 ^ 5 - 1 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 11 of degree 9. -/
def q9_11 (u : Fin 3 → ℝ) : ℝ := 8 * u 0 ^ 5*u 1 ^ 4 - 48 * u 0 ^ 5*u 1 ^ 2*u 2 ^ 2 + 8 * u 0 ^ 5*u 2 ^ 4 - 8 * u 0 ^ 3*u 1 ^ 6 + 40 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 + 40 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 8 * u 0 ^ 3*u 2 ^ 6 + 1 * u 0*u 1 ^ 8 - 4 * u 0*u 1 ^ 6*u 2 ^ 2 - 10 * u 0*u 1 ^ 4*u 2 ^ 4 - 4 * u 0*u 1 ^ 2*u 2 ^ 6 + 1 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 12 of degree 9. -/
def q9_12 (u : Fin 3 → ℝ) : ℝ := 192 * u 0 ^ 6*u 1 ^ 2*u 2 - 64 * u 0 ^ 6*u 2 ^ 3 - 360 * u 0 ^ 4*u 1 ^ 4*u 2 - 240 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 120 * u 0 ^ 4*u 2 ^ 5 + 108 * u 0 ^ 2*u 1 ^ 6*u 2 + 180 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 36 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 36 * u 0 ^ 2*u 2 ^ 7 - 3 * u 1 ^ 8*u 2 - 8 * u 1 ^ 6*u 2 ^ 3 - 6 * u 1 ^ 4*u 2 ^ 5 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 13 of degree 9. -/
def q9_13 (u : Fin 3 → ℝ) : ℝ := 64 * u 0 ^ 6*u 1 ^ 3 - 192 * u 0 ^ 6*u 1*u 2 ^ 2 - 120 * u 0 ^ 4*u 1 ^ 5 + 240 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 360 * u 0 ^ 4*u 1*u 2 ^ 4 + 36 * u 0 ^ 2*u 1 ^ 7 - 36 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 - 180 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 108 * u 0 ^ 2*u 1*u 2 ^ 6 - 1 * u 1 ^ 9 + 6 * u 1 ^ 5*u 2 ^ 4 + 8 * u 1 ^ 3*u 2 ^ 6 + 3 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 14 of degree 9. -/
def q9_14 (u : Fin 3 → ℝ) : ℝ := 32 * u 0 ^ 7*u 1*u 2 - 112 * u 0 ^ 5*u 1 ^ 3*u 2 - 112 * u 0 ^ 5*u 1*u 2 ^ 3 + 70 * u 0 ^ 3*u 1 ^ 5*u 2 + 140 * u 0 ^ 3*u 1 ^ 3*u 2 ^ 3 + 70 * u 0 ^ 3*u 1*u 2 ^ 5 - 7 * u 0*u 1 ^ 7*u 2 - 21 * u 0*u 1 ^ 5*u 2 ^ 3 - 21 * u 0*u 1 ^ 3*u 2 ^ 5 - 7 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 15 of degree 9. -/
def q9_15 (u : Fin 3 → ℝ) : ℝ := 32 * u 0 ^ 7*u 1 ^ 2 - 32 * u 0 ^ 7*u 2 ^ 2 - 112 * u 0 ^ 5*u 1 ^ 4 + 112 * u 0 ^ 5*u 2 ^ 4 + 70 * u 0 ^ 3*u 1 ^ 6 + 70 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 - 70 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 70 * u 0 ^ 3*u 2 ^ 6 - 7 * u 0*u 1 ^ 8 - 14 * u 0*u 1 ^ 6*u 2 ^ 2 + 14 * u 0*u 1 ^ 2*u 2 ^ 6 + 7 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 16 of degree 9. -/
def q9_16 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 8*u 2 - 896 * u 0 ^ 6*u 1 ^ 2*u 2 - 896 * u 0 ^ 6*u 2 ^ 3 + 1120 * u 0 ^ 4*u 1 ^ 4*u 2 + 2240 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 1120 * u 0 ^ 4*u 2 ^ 5 - 280 * u 0 ^ 2*u 1 ^ 6*u 2 - 840 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 - 840 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 280 * u 0 ^ 2*u 2 ^ 7 + 7 * u 1 ^ 8*u 2 + 28 * u 1 ^ 6*u 2 ^ 3 + 42 * u 1 ^ 4*u 2 ^ 5 + 28 * u 1 ^ 2*u 2 ^ 7 + 7 * u 2 ^ 9

/-- Harmonic basis polynomial 17 of degree 9. -/
def q9_17 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 8*u 1 - 896 * u 0 ^ 6*u 1 ^ 3 - 896 * u 0 ^ 6*u 1*u 2 ^ 2 + 1120 * u 0 ^ 4*u 1 ^ 5 + 2240 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 1120 * u 0 ^ 4*u 1*u 2 ^ 4 - 280 * u 0 ^ 2*u 1 ^ 7 - 840 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 - 840 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 280 * u 0 ^ 2*u 1*u 2 ^ 6 + 7 * u 1 ^ 9 + 28 * u 1 ^ 7*u 2 ^ 2 + 42 * u 1 ^ 5*u 2 ^ 4 + 28 * u 1 ^ 3*u 2 ^ 6 + 7 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 18 of degree 9. -/
def q9_18 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 9 - 2304 * u 0 ^ 7*u 1 ^ 2 - 2304 * u 0 ^ 7*u 2 ^ 2 + 6048 * u 0 ^ 5*u 1 ^ 4 + 12096 * u 0 ^ 5*u 1 ^ 2*u 2 ^ 2 + 6048 * u 0 ^ 5*u 2 ^ 4 - 3360 * u 0 ^ 3*u 1 ^ 6 - 10080 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 - 10080 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 3360 * u 0 ^ 3*u 2 ^ 6 + 315 * u 0*u 1 ^ 8 + 1260 * u 0*u 1 ^ 6*u 2 ^ 2 + 1890 * u 0*u 1 ^ 4*u 2 ^ 4 + 1260 * u 0*u 1 ^ 2*u 2 ^ 6 + 315 * u 0*u 2 ^ 8

/-- **The addition theorem at degree 9**, in homogeneous form so that it is a plain
polynomial identity — no unit-vector side conditions. -/
theorem kernel9 (u v : Fin 3 → ℝ) :
    19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7 * (dot3 u u) * (dot3 v v)
        + 18018 * (dot3 u v) ^ 5 * ((dot3 u u) * (dot3 v v)) ^ 2
        - 4620 * (dot3 u v) ^ 3 * ((dot3 u u) * (dot3 v v)) ^ 3
        + 315 * (dot3 u v) * ((dot3 u u) * (dot3 v v)) ^ 4) / 128)
      = (230945/32768) * q9_0 u * q9_0 v + (230945/32768) * q9_1 u * q9_1 v + (2078505/256) * q9_2 u * q9_2 v + (2078505/16384) * q9_3 u * q9_3 v + (122265/32768) * q9_4 u * q9_4 v + (122265/32768) * q9_5 u * q9_5 v + (40755/512) * q9_6 u * q9_6 v + (40755/2048) * q9_7 u * q9_7 v + (24453/8192) * q9_8 u * q9_8 v + (24453/8192) * q9_9 u * q9_9 v + (855855/256) * q9_10 u * q9_10 v + (855855/4096) * q9_11 u * q9_11 v + (21945/8192) * q9_12 u * q9_12 v + (21945/8192) * q9_13 u * q9_13 v + (9405/512) * q9_14 u * q9_14 v + (9405/2048) * q9_15 u * q9_15 v + (855/16384) * q9_16 u * q9_16 v + (855/16384) * q9_17 u * q9_17 v + (19/16384) * q9_18 u * q9_18 v := by
  simp only [dot3, q9_0, q9_1, q9_2, q9_3, q9_4, q9_5, q9_6, q9_7, q9_8, q9_9, q9_10, q9_11, q9_12, q9_13, q9_14, q9_15, q9_16, q9_17, q9_18]
  ring

/-- Pulling a weighted square out of a double sum. -/
theorem sq_expand (S : Finset (Fin 3 → ℝ)) (w : ℝ) (q : (Fin 3 → ℝ) → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, (w * q u * q v) = w * (∑ u ∈ S, q u) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

#check kernel9

/-- **Degree 9 positivity**: `∑∑P₉(⟨u,v⟩) ≥ 0`. SOS certificate: 19 squares, one for
each dimension of the space of degree-9 harmonics. -/
theorem pd_nine {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
        + 4620 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
      ≤ 12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
        + 18018 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + 315 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v) := by
  have e0 : ∑ u ∈ S, ∑ v ∈ S, ((230945/32768) * q9_0 u * q9_0 v)
      = (230945/32768) * (∑ u ∈ S, q9_0 u) ^ 2 := sq_expand S _ _
  have e1 : ∑ u ∈ S, ∑ v ∈ S, ((230945/32768) * q9_1 u * q9_1 v)
      = (230945/32768) * (∑ u ∈ S, q9_1 u) ^ 2 := sq_expand S _ _
  have e2 : ∑ u ∈ S, ∑ v ∈ S, ((2078505/256) * q9_2 u * q9_2 v)
      = (2078505/256) * (∑ u ∈ S, q9_2 u) ^ 2 := sq_expand S _ _
  have e3 : ∑ u ∈ S, ∑ v ∈ S, ((2078505/16384) * q9_3 u * q9_3 v)
      = (2078505/16384) * (∑ u ∈ S, q9_3 u) ^ 2 := sq_expand S _ _
  have e4 : ∑ u ∈ S, ∑ v ∈ S, ((122265/32768) * q9_4 u * q9_4 v)
      = (122265/32768) * (∑ u ∈ S, q9_4 u) ^ 2 := sq_expand S _ _
  have e5 : ∑ u ∈ S, ∑ v ∈ S, ((122265/32768) * q9_5 u * q9_5 v)
      = (122265/32768) * (∑ u ∈ S, q9_5 u) ^ 2 := sq_expand S _ _
  have e6 : ∑ u ∈ S, ∑ v ∈ S, ((40755/512) * q9_6 u * q9_6 v)
      = (40755/512) * (∑ u ∈ S, q9_6 u) ^ 2 := sq_expand S _ _
  have e7 : ∑ u ∈ S, ∑ v ∈ S, ((40755/2048) * q9_7 u * q9_7 v)
      = (40755/2048) * (∑ u ∈ S, q9_7 u) ^ 2 := sq_expand S _ _
  have e8 : ∑ u ∈ S, ∑ v ∈ S, ((24453/8192) * q9_8 u * q9_8 v)
      = (24453/8192) * (∑ u ∈ S, q9_8 u) ^ 2 := sq_expand S _ _
  have e9 : ∑ u ∈ S, ∑ v ∈ S, ((24453/8192) * q9_9 u * q9_9 v)
      = (24453/8192) * (∑ u ∈ S, q9_9 u) ^ 2 := sq_expand S _ _
  have e10 : ∑ u ∈ S, ∑ v ∈ S, ((855855/256) * q9_10 u * q9_10 v)
      = (855855/256) * (∑ u ∈ S, q9_10 u) ^ 2 := sq_expand S _ _
  have e11 : ∑ u ∈ S, ∑ v ∈ S, ((855855/4096) * q9_11 u * q9_11 v)
      = (855855/4096) * (∑ u ∈ S, q9_11 u) ^ 2 := sq_expand S _ _
  have e12 : ∑ u ∈ S, ∑ v ∈ S, ((21945/8192) * q9_12 u * q9_12 v)
      = (21945/8192) * (∑ u ∈ S, q9_12 u) ^ 2 := sq_expand S _ _
  have e13 : ∑ u ∈ S, ∑ v ∈ S, ((21945/8192) * q9_13 u * q9_13 v)
      = (21945/8192) * (∑ u ∈ S, q9_13 u) ^ 2 := sq_expand S _ _
  have e14 : ∑ u ∈ S, ∑ v ∈ S, ((9405/512) * q9_14 u * q9_14 v)
      = (9405/512) * (∑ u ∈ S, q9_14 u) ^ 2 := sq_expand S _ _
  have e15 : ∑ u ∈ S, ∑ v ∈ S, ((9405/2048) * q9_15 u * q9_15 v)
      = (9405/2048) * (∑ u ∈ S, q9_15 u) ^ 2 := sq_expand S _ _
  have e16 : ∑ u ∈ S, ∑ v ∈ S, ((855/16384) * q9_16 u * q9_16 v)
      = (855/16384) * (∑ u ∈ S, q9_16 u) ^ 2 := sq_expand S _ _
  have e17 : ∑ u ∈ S, ∑ v ∈ S, ((855/16384) * q9_17 u * q9_17 v)
      = (855/16384) * (∑ u ∈ S, q9_17 u) ^ 2 := sq_expand S _ _
  have e18 : ∑ u ∈ S, ∑ v ∈ S, ((19/16384) * q9_18 u * q9_18 v)
      = (19/16384) * (∑ u ∈ S, q9_18 u) ^ 2 := sq_expand S _ _
  have hpt : ∀ u ∈ S, ∀ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
        = (230945/32768) * q9_0 u * q9_0 v + (230945/32768) * q9_1 u * q9_1 v + (2078505/256) * q9_2 u * q9_2 v + (2078505/16384) * q9_3 u * q9_3 v + (122265/32768) * q9_4 u * q9_4 v + (122265/32768) * q9_5 u * q9_5 v + (40755/512) * q9_6 u * q9_6 v + (40755/2048) * q9_7 u * q9_7 v + (24453/8192) * q9_8 u * q9_8 v + (24453/8192) * q9_9 u * q9_9 v + (855855/256) * q9_10 u * q9_10 v + (855855/4096) * q9_11 u * q9_11 v + (21945/8192) * q9_12 u * q9_12 v + (21945/8192) * q9_13 u * q9_13 v + (9405/512) * q9_14 u * q9_14 v + (9405/2048) * q9_15 u * q9_15 v + (855/16384) * q9_16 u * q9_16 v + (855/16384) * q9_17 u * q9_17 v + (19/16384) * q9_18 u * q9_18 v := by
    intro u hu v hv
    have h := kernel9 u v
    rw [hunit u hu, hunit v hv] at h
    rw [← h]; ring
  have hchain : ∑ u ∈ S, ∑ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
      = (230945/32768) * (∑ u ∈ S, q9_0 u) ^ 2 + (230945/32768) * (∑ u ∈ S, q9_1 u) ^ 2 + (2078505/256) * (∑ u ∈ S, q9_2 u) ^ 2 + (2078505/16384) * (∑ u ∈ S, q9_3 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9_4 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9_5 u) ^ 2 + (40755/512) * (∑ u ∈ S, q9_6 u) ^ 2 + (40755/2048) * (∑ u ∈ S, q9_7 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9_8 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9_9 u) ^ 2 + (855855/256) * (∑ u ∈ S, q9_10 u) ^ 2 + (855855/4096) * (∑ u ∈ S, q9_11 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9_12 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9_13 u) ^ 2 + (9405/512) * (∑ u ∈ S, q9_14 u) ^ 2 + (9405/2048) * (∑ u ∈ S, q9_15 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9_16 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9_17 u) ^ 2 + (19/16384) * (∑ u ∈ S, q9_18 u) ^ 2 := by
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv]
    simp only [Finset.sum_add_distrib, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  have hagg : ∑ u ∈ S, ∑ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
      = 19 / 128 * (12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
          - 25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
          + 18018 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
          - 4620 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
          + 315 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hnn : (0:ℝ) ≤ (230945/32768) * (∑ u ∈ S, q9_0 u) ^ 2 + (230945/32768) * (∑ u ∈ S, q9_1 u) ^ 2 + (2078505/256) * (∑ u ∈ S, q9_2 u) ^ 2 + (2078505/16384) * (∑ u ∈ S, q9_3 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9_4 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9_5 u) ^ 2 + (40755/512) * (∑ u ∈ S, q9_6 u) ^ 2 + (40755/2048) * (∑ u ∈ S, q9_7 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9_8 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9_9 u) ^ 2 + (855855/256) * (∑ u ∈ S, q9_10 u) ^ 2 + (855855/4096) * (∑ u ∈ S, q9_11 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9_12 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9_13 u) ^ 2 + (9405/512) * (∑ u ∈ S, q9_14 u) ^ 2 + (9405/2048) * (∑ u ∈ S, q9_15 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9_16 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9_17 u) ^ 2 + (19/16384) * (∑ u ∈ S, q9_18 u) ^ 2 := by
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hfin := hagg.symm.trans hchain
  linarith [hfin, hnn]


/-- **The Delsarte bound.** If `f` is non-positive on the off-diagonal inner products and its
aggregated positivity gives `c₀N² ≤ ∑∑f`, then `N ≤ f(1)/c₀`.

The `hpos` hypothesis is what the degree-by-degree positivity facts above supply, once `f` is
written with non-negative Legendre coefficients. -/
theorem lp_bound {S : Finset (Fin 3 → ℝ)} {f : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (hne : S.Nonempty) (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hoff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f (dot3 u v) ≤ 0)
    (hpos : c0 * (S.card : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v)) :
    (S.card : ℝ) ≤ f 1 / c0 := by
  classical
  have hrow : ∀ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ f 1 := by
    intro u hu
    rw [← Finset.add_sum_erase S _ hu, hunit u hu]
    have : ∑ v ∈ S.erase u, f (dot3 u v) ≤ 0 :=
      Finset.sum_nonpos fun v hv =>
        hoff u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv))
    linarith
  have hle : ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ (S.card : ℝ) * f 1 := by
    calc ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ ∑ _u ∈ S, f 1 := Finset.sum_le_sum hrow
      _ = (S.card : ℝ) * f 1 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  rw [le_div_iff₀ hc0]
  nlinarith [hpos, hle]


/-! ## The bound: at most thirteen

Assembling the certificate. `f(t) = (t + 15/17)²(t + 7/22)²(t − 1/2)` has all six Legendre
coefficients positive (`c₀ = 121538/524535`), so degrees 1–5 positivity gives
`c₀N² ≤ ∑∑f`; and its factored form makes `f ≤ 0` on `t ≤ 1/2` immediate. Then
`N ≤ f(1)/c₀ = 807360/60769 = 13.2857… < 14`.

The rational certificate was found by exact search near the numerical LP optimum
(`scripts/delsarte_lp.py`); the true optimum `93/7` is not attained at nice rationals but is
not needed — anything below 14 suffices. -/

/-- **At most thirteen unit vectors on `S²` can be pairwise at angle `≥ 60°`.**

This is the Newton–Gregory bound. It is *not* the kissing number, which is 12: no
linear-programming certificate can reach 12, since the LP optimum saturates near 13.16
(see `scripts/delsarte_lp.py`). Closing the last unit needs Musin's cap extension. -/
theorem card_le_thirteen {S : Finset (Fin 3 → ℝ)} (hne : S.Nonempty)
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1 / 2) :
    S.card ≤ 13 := by
  have hcard : ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) = ((S.card : ℝ)) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- expand ∑∑f in the monomial basis
  have hexp : ∑ u ∈ S, ∑ v ∈ S,
        ((dot3 u v + 15/17) ^ 2 * (dot3 u v + 7/22) ^ 2 * (dot3 u v - 1/2))
      = (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + (711/374) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4)
        + (112215/139876) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
        + (-91561/279752) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2)
        + (-9030/34969) * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)
        + (-11025/279752) * ((S.card : ℝ)) ^ 2 := by
    rw [← hcard]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have key := lp_bound (f := fun t => (t + 15/17) ^ 2 * (t + 7/22) ^ 2 * (t - 1/2))
    (c0 := 121538/524535) (by norm_num) hne hunit
    (fun u hu v hv huv => by
      have h := hcode u hu v hv huv
      nlinarith [mul_nonneg (sq_nonneg (dot3 u v + 15/17)) (sq_nonneg (dot3 u v + 7/22))])
    (by
      rw [hexp]
      linarith [pd_one S, pd_two hunit, pd_three hunit, pd_four hunit, pd_five hunit])
  norm_num at key
  have h14 : (S.card : ℝ) < 14 := lt_of_le_of_lt key (by norm_num)
  have : S.card < 14 := by exact_mod_cast h14
  omega


/-! ## Musin's polynomial

`pd_nine` exists in order to run Musin's `13 → 12` argument, whose engine is the degree-9
polynomial

`f = P₀ + (8/5)P₁ + (87/25)P₂ + (33/20)P₃ + (49/25)P₄ + (1/10)P₅ + (8/25)P₉`

with every Legendre coefficient nonnegative and `c₀ = 1`. Two properties are needed of it, and
both are proved here: it is nonpositive on `[-59/100, 1/2]`, and — because of the nonnegative
coefficients — it aggregates to `S(X) ≥ N²`.

What is *not* here is Musin's Lemma 3, `S(X) < 13N`, which is where the remaining work is. -/

/-- Musin's degree-9 polynomial, cleared of denominators. `f(1) = 1011/100`. -/
noncomputable def musinF (t : ℝ) : ℝ :=
  (12155 * t ^ 9 - 25740 * t ^ 7 + 18333 * t ^ 5 + 3430 * t ^ 4 - 3320 * t ^ 3
    - 852 * t ^ 2 + 40 * t - 2) / 400

theorem musinF_one : musinF 1 = 1011 / 100 := by rw [musinF]; norm_num

/-- **Musin's polynomial is nonpositive on `[-59/100, 1/2]`.**

The certificate is Markov–Lukács: `-f = (t + 59/100)·s₁ + (1/2 - t)·s₂` with `s₁, s₂` sums of
squares, found by semidefinite programming and rounded to exact rationals (the rounding
fix-up decouples into 2×2 blocks, so the identity below holds in `ℚ` on the nose).

`f(1/2) = -37/204800`, so the bound is tight at the right endpoint; the interior margins are
about ten times larger. -/
theorem musin_f_nonpos {t : ℝ} (h1 : -59/100 ≤ t) (h2 : t ≤ 1/2) : musinF t ≤ 0 := by
  rw [musinF, div_nonpos_iff]
  refine Or.inr ⟨?_, by norm_num⟩
  have h3 : (0:ℝ) ≤ t + 59/100 := by linarith
  have h4 : (0:ℝ) ≤ 1/2 - t := by linarith
  have hs1 : (0:ℝ) ≤ (76759/54500) * ((1) + (-842134/76759) * t ^ 1 + (-464558/76759) * t ^ 2 + (3771727/76759) * t ^ 3 + (-132653/76759) * t ^ 4) ^ 2 + (2616739186267/4183365500) * ((1) * t ^ 1 + (431129169756/2616739186267) * t ^ 2 + (-22829378928093/5233478372534) * t ^ 3 + (418681567591/5233478372534) * t ^ 4) ^ 2 + (1777661204577598786/35653071412887875) * ((1) * t ^ 2 + (-4356941067553075609/14221289636620790288) * t ^ 3 + (-11789733994343664415/3555322409155197572) * t ^ 4) ^ 2 + (46353258851414245898271797/1550120570391666141392000) * ((1) * t ^ 3 + (-89878604644034594828810684/46353258851414245898271797) * t ^ 4) ^ 2 + (161868258469202893132067892075819/10105010429608305605823251746000) * ((1) * t ^ 4) ^ 2 := by positivity
  have hs2 : (0:ℝ) ≤ (6371219/2725000) * ((1) + (-56780825/6371219) * t ^ 1 + (-221468925/6371219) * t ^ 2 + (-55805275/6371219) * t ^ 3 + (214195900/6371219) * t ^ 4) ^ 2 + (3217439334398281/4340392943750) * ((1) * t ^ 1 + (19870226658908075/6434878668796562) * t ^ 2 + (360070864703775/415153462503004) * t ^ 3 + (-16272903313094925/6434878668796562) * t ^ 4) ^ 2 + (3894100270926675641793913/8767522186235315725000) * ((1) * t ^ 2 + (26386852109817979581690125/7788200541853351283587826) * t ^ 3 + (11175551424216615889376125/3894100270926675641793913) * t ^ 4) ^ 2 + (6680895412158831544502159412809751/10611423238275191123888412925000) * ((1) * t ^ 3 + (11275539445581133283917134528224150/6680895412158831544502159412809751) * t ^ 4) ^ 2 + (3866907613045866568310813169825566054/728217599925312638350735375996262859) * ((1) * t ^ 4) ^ 2 := by positivity
  nlinarith [mul_nonneg h3 hs1, mul_nonneg h4 hs2]

/-- **Musin's Lemma 2**: `S(X) ≥ N²` for any set of unit vectors.

Immediate from the Legendre positivity rungs, since every coefficient of `f` is nonnegative
and the constant one is `1`. This is the half of Musin's argument that the linear-programming
machinery supplies; the other half, `S(X) < 13N`, is the open part. -/
theorem musin_lemma2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    ((S.card : ℝ)) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) := by
  have hcard : ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) = ((S.card : ℝ)) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp : 400 * (∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v))
      = 12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
        - 25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
        + 18333 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + 3430 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4)
        - 3320 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
        - 852 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2)
        + 40 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)
        - 2 * ((S.card : ℝ)) ^ 2 := by
    rw [← hcard]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [musinF]; ring
  linarith [pd_one S, pd_two hunit, pd_three hunit, pd_four hunit, pd_five hunit,
    pd_nine hunit, hexp]

/-- **`f(s) ≤ f(-1) = 277/100` on `[-1, -59/100]`.**

The far half of the picture: a point deep in the cap contributes at most what the antipode
itself contributes. Markov–Lukács again, but `f(-1) = 277/100` *exactly*, so the polynomial
`1108 - 400f` has a genuine root at the left endpoint and the Gram matrix there is forced to
be singular. Dividing that root out first leaves a degree-8 problem that is strictly positive
and very well conditioned. -/
theorem musinF_le_antipode {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ -59/100) :
    musinF s ≤ 277/100 := by
  have h3 : (0:ℝ) ≤ s + 1 := by linarith
  have h4 : (0:ℝ) ≤ -59/100 - s := by linarith
  have hs0 : (0:ℝ) ≤ (35603114833/4000000) * ((1) + (1509340609013/1780155741650) * s ^ 1 + (-10241552784/35603114833) * s ^ 2 + (10085189216/35603114833) * s ^ 3 + (15755402900/35603114833) * s ^ 4) ^ 2 + (3179788589364019615154631/356031148330000000000) * ((1) * s ^ 1 + (604008504460331379657700/1059929529788006538384877) * s ^ 2 + (-1179707744912929194870400/3179788589364019615154631) * s ^ 3 + (16363887445731573105000/1059929529788006538384877) * s ^ 4) ^ 2 + (900540702154730556505519399459272333/105992952978800653838487700000000) * ((1) * s ^ 2 + (807694259683317744885137378001063359/1801081404309461113011038798918544666) * s ^ 3 + (-444293271660575187268775948381816800/900540702154730556505519399459272333) * s ^ 4) ^ 2 + (4084651109103329394814576343442985793382100524643/360216280861892222602207759783708933200000000) * ((1) * s ^ 3 + (3855005076418804734659875742891127631865088730468/4084651109103329394814576343442985793382100524643) * s ^ 4) ^ 2 + (296950049373516718456396446358977384488424406011291626196151/306348833182749704611093225758223934503657539348225000000) * ((1) * s ^ 4) ^ 2 := by positivity
  have hs1 : (0:ℝ) ≤ (528188387/40000) * ((1) + (-4027188384/13204709675) * s ^ 1 + (72781289/2640941935) * s ^ 2 + (-517044726/2640941935) * s ^ 3) ^ 2 + (74469497772628270947/6602354837500000) * ((1) * s ^ 1 + (-918715570409667015/49646331848418847298) * s ^ 2 + (19777273403232150565/74469497772628270947) * s ^ 3) ^ 2 + (1172697552184277282706000807643/49646331848418847298000000) * ((1) * s ^ 2 + (-871746286494808151842503424670/1172697552184277282706000807643) * s ^ 3) ^ 2 + (22310367357327284425966292475722388918889/1759046328276415924059001211464500000) * ((1) * s ^ 3) ^ 2 := by positivity
  have key : (0:ℝ) ≤ (s + 1) * (((35603114833/4000000) * ((1) + (1509340609013/1780155741650) * s ^ 1 + (-10241552784/35603114833) * s ^ 2 + (10085189216/35603114833) * s ^ 3 + (15755402900/35603114833) * s ^ 4) ^ 2 + (3179788589364019615154631/356031148330000000000) * ((1) * s ^ 1 + (604008504460331379657700/1059929529788006538384877) * s ^ 2 + (-1179707744912929194870400/3179788589364019615154631) * s ^ 3 + (16363887445731573105000/1059929529788006538384877) * s ^ 4) ^ 2 + (900540702154730556505519399459272333/105992952978800653838487700000000) * ((1) * s ^ 2 + (807694259683317744885137378001063359/1801081404309461113011038798918544666) * s ^ 3 + (-444293271660575187268775948381816800/900540702154730556505519399459272333) * s ^ 4) ^ 2 + (4084651109103329394814576343442985793382100524643/360216280861892222602207759783708933200000000) * ((1) * s ^ 3 + (3855005076418804734659875742891127631865088730468/4084651109103329394814576343442985793382100524643) * s ^ 4) ^ 2 + (296950049373516718456396446358977384488424406011291626196151/306348833182749704611093225758223934503657539348225000000) * ((1) * s ^ 4) ^ 2) + (s + 1) * (-59/100 - s) * ((528188387/40000) * ((1) + (-4027188384/13204709675) * s ^ 1 + (72781289/2640941935) * s ^ 2 + (-517044726/2640941935) * s ^ 3) ^ 2 + (74469497772628270947/6602354837500000) * ((1) * s ^ 1 + (-918715570409667015/49646331848418847298) * s ^ 2 + (19777273403232150565/74469497772628270947) * s ^ 3) ^ 2 + (1172697552184277282706000807643/49646331848418847298000000) * ((1) * s ^ 2 + (-871746286494808151842503424670/1172697552184277282706000807643) * s ^ 3) ^ 2 + (22310367357327284425966292475722388918889/1759046328276415924059001211464500000) * ((1) * s ^ 3) ^ 2)) :=
    mul_nonneg h3 (add_nonneg hs0 (mul_nonneg (mul_nonneg h3 h4) hs1))
  rw [musinF, div_le_iff₀ (by norm_num : (0:ℝ) < 400)]
  nlinarith [key]

/-- **`h₀ < 13` and `h₁ < 13`**, the first two cases of Musin's Lemma 3.

`h₀ = f(1) = 1011/100`. `h₁ = f(1) + f(-1) = 1288/100 = 12.88`: a single point in the cap
contributes at most `f(-1)`. Both are comfortably under `13`; the remaining cases `h₂, h₃, h₄`
need the geometry of several points in the cap and are not proved here. -/
theorem musin_h_zero : musinF 1 < 13 := by rw [musinF]; norm_num

theorem musin_h_one {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ -59/100) :
    musinF 1 + musinF s < 13 := by
  have h := musinF_le_antipode h1 h2
  have h0 : musinF 1 = 1011/100 := by rw [musinF]; norm_num
  rw [h0]
  linarith

/-! ## Harvesting thirteen

`card_le_thirteen` is unconditional, so the physics it implies should be too. It is stated
for `Fin 3 → ℝ` with `dot3`; the configurations live in `EuclideanSpace ℝ (Fin 3)` with its
norm. The two are the same type, and these lemmas are the dictionary. -/

theorem dot3_eq_inner (u v : E3) : dot3 u v = inner ℝ u v := by
  rw [PiLp.inner_apply]
  simp [dot3, Fin.sum_univ_three, RCLike.inner_apply]
  ring

theorem dot3_self_of_norm {u : E3} (h : ‖u‖ = 1) : dot3 u u = 1 := by
  rw [dot3_eq_inner, real_inner_self_eq_norm_sq, h]
  norm_num

theorem dot3_le_half {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 ≤ dist u v) :
    dot3 u v ≤ 1 / 2 := by
  have hsq : (1 : ℝ) ≤ dist u v ^ 2 := by nlinarith [dist_nonneg (x := u) (y := v)]
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv] at hsq
  rw [dot3_eq_inner]
  linarith

/-- **The Newton–Gregory bound, in the configuration's own language.**

`EuclideanSpace ℝ (Fin 3)` is `WithLp 2 (Fin 3 → ℝ)`, which is a *structure*, not a type
synonym — so the plain-function statement has to be transported across `WithLp.ofLp`. -/
theorem kissing_le_thirteen (S : Finset E3) (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) : S.card ≤ 13 := by
  classical
  have hinj : Set.InjOn (fun u : E3 => WithLp.ofLp u) ↑S :=
    fun a _ b _ h => WithLp.ofLp_injective _ h
  rw [← Finset.card_image_of_injOn hinj]
  set T : Finset (Fin 3 → ℝ) := S.image (fun u : E3 => WithLp.ofLp u) with hT
  have hmem : ∀ x ∈ T, ∃ w ∈ S, WithLp.ofLp w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw, rfl⟩
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  refine card_le_thirteen hne (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    exact dot3_self_of_norm (hunit w hw)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    obtain ⟨w', hw', rfl⟩ := hmem y hy
    exact dot3_le_half (hunit w hw) (hunit w' hw')
      (hsep w hw w' hw' fun h => hxy (by rw [h]))

/-- **Unconditional**: no particle has more than thirteen bonds. -/
theorem card_neighbors_le_thirteen {X : Finset E3} (hX : HardCore X) (z : E3) :
    (neighbors X z).card ≤ 13 := by
  classical
  have hinj : Set.InjOn (· - z) (neighbors X z) := fun a _ b _ h => by
    simpa using sub_left_injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine kissing_le_thirteen _ ?_ ?_
  · intro u hu
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu
    obtain ⟨w, ⟨_, hw2⟩, rfl⟩ := hu
    rw [← hw2, dist_eq_norm]
    exact norm_sub_rev w z
  · intro u hu v hv huv
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu hv
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hu
    obtain ⟨b, ⟨hb1, _⟩, rfl⟩ := hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    have hd : dist (a - z) (b - z) = dist a b := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hd]
    exact hX a ha1 b hb1 hab

/-- **Unconditional bulk bound**, `2E ≤ 13N`. -/
theorem contactCount_le_thirteen {X : Finset E3} (hX : HardCore X) :
    contactCount X ≤ 13 * X.card := by
  calc contactCount X ≤ ∑ _z ∈ X, 13 :=
        Finset.sum_le_sum fun z _ => card_neighbors_le_thirteen hX z
    _ = 13 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The energy of a hard-core configuration in space: `-1` per bond. -/
noncomputable def energy (X : Finset E3) : ℝ := -(contactCount X : ℝ) / 2

/-- **`E ≥ −6.5N`, unconditionally.**

The kissing bound `12` would give `−6N`, and that is the true constant; `13` is what a
linear-programming certificate can prove, and `13.158` is what the method can *ever* prove
(`scripts/delsarte_lp.py`). The gap of one half per particle is the whole thirteen-spheres
problem. -/
theorem energy_ge_thirteen {X : Finset E3} (hX : HardCore X) :
    -(13 / 2 : ℝ) * X.card ≤ energy X := by
  have h := contactCount_le_thirteen hX
  have hr : (contactCount X : ℝ) ≤ 13 * (X.card : ℝ) := by exact_mod_cast h
  rw [energy]
  linarith

/-- The conditional bound, for comparison: the kissing number `12` gives `−6N`. -/
theorem energy_ge_twelve (hk : KissingBound3) {X : Finset E3} (hX : HardCore X) :
    -6 * (X.card : ℝ) ≤ energy X := by
  have h := contactCount_le hk hX
  have hr : (contactCount X : ℝ) ≤ 12 * (X.card : ℝ) := by exact_mod_cast h
  rw [energy]
  linarith

end Kissing3D

end

section

set_option linter.style.header false
set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

/-!
# At most four contacts in the cap

Musin's `13 → 12` scheme splits the thirteen putative contacts of a unit sphere into those
lying in a cap of angular radius `θ₀ = arccos(59/100) ≈ 53.84°` around a chosen axis `p`, and
those outside it. The outside points are handled by `musin_f_nonpos` and `musinF_le_antipode`;
the inside points by the `h_m` lemmas, `musin_h_zero` through `musin_h_four`. For that split to
close, the number of points **inside** the cap must be at most four.

Musin proves this — his Lemma 2 — by spherical trigonometry. The proof here is the same
computation organised as **direction counting**.

## The argument

Project the cap points `y₁, …, y_m` onto `p^⊥`, a **two**-dimensional space. Write
`cⱼ = ⟨p, yⱼ⟩ ≥ 59/100` and `zⱼ = yⱼ − cⱼ p`, so `‖zⱼ‖² = 1 − cⱼ²`. The separation
`⟨yᵢ, yⱼ⟩ ≤ 1/2` becomes, after projecting and normalising,

`cos ∠(zᵢ, zⱼ) = (⟨yᵢ,yⱼ⟩ − cᵢcⱼ) / √((1−cᵢ²)(1−cⱼ²)) ≤ (1/2 − cᵢcⱼ) / √((1−cᵢ²)(1−cⱼ²))`,

and the right-hand side is **increasing in each of `cᵢ`, `cⱼ`** on `[59/100, 1]`: its
`cᵢ`-derivative has numerator `cⱼ − cᵢ/2 ≥ 59/100 − 1/2 > 0`. So it is largest at the corner
`cᵢ = cⱼ = 59/100`, where it equals

`(1/2 − (59/100)²) / (1 − (59/100)²) = 1519/6519 = 0.23301…`.

That is `cos 76.52°`, and `76.52° > 72° = 2π/5`. Five directions in a plane pairwise more than
`2π/5` apart would need more than a full turn. Hence `m ≤ 4`.

The `2π/5` threshold is why `Real.cos_pi_div_five` appears: the comparison
`1519/6519 < cos(2π/5) = (√5 − 1)/4` is what makes the count work, and it is exact — no
numerical approximation of `π` is needed anywhere.
-/

namespace Kissing3D

open Real

/-! ### The frame -/

/-- The cross product, in coordinates. Together with `p` and `e` it completes an orthonormal
frame, which is all it is used for. -/
def cross3 (p e : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  if i = 0 then p 1 * e 2 - p 2 * e 1
  else if i = 1 then p 2 * e 0 - p 0 * e 2
  else p 0 * e 1 - p 1 * e 0

@[simp] theorem cross3_zero (p e : Fin 3 → ℝ) : cross3 p e 0 = p 1 * e 2 - p 2 * e 1 := rfl

@[simp] theorem cross3_one (p e : Fin 3 → ℝ) : cross3 p e 1 = p 2 * e 0 - p 0 * e 2 := rfl

@[simp] theorem cross3_two (p e : Fin 3 → ℝ) : cross3 p e 2 = p 0 * e 1 - p 1 * e 0 := rfl

/-- **Parseval in the frame `{p, e, p × e}`.** For `p` and `e` orthonormal in `ℝ³` the three
vectors form an orthonormal basis, so every inner product splits into three coordinates. The
proof is ideal membership: the certificate below was computed once and is checked by `ring`. -/
theorem parseval3 (p e u v : Fin 3 → ℝ) (hp : dot3 p p = 1) (he : dot3 e e = 1)
    (hpe : dot3 p e = 0) :
    dot3 u v = dot3 p u * dot3 p v + dot3 e u * dot3 e v
             + dot3 (cross3 p e) u * dot3 (cross3 p e) v := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two] at *
  linear_combination
    (-e 0 ^ 2 * u 1 * v 1 + e 0 * e 1 * u 0 * v 1 + e 0 * e 1 * u 1 * v 0
      + e 0 * e 2 * u 0 * v 2 + e 0 * e 2 * u 2 * v 0 - e 1 ^ 2 * u 0 * v 0
      + e 1 * e 2 * u 1 * v 2 + e 1 * e 2 * u 2 * v 1 - e 2 ^ 2 * u 0 * v 0
      - e 2 ^ 2 * u 1 * v 1 + e 2 ^ 2 * u 2 * v 2 - u 2 * v 2) * hp
    + (p 0 ^ 2 * u 0 * v 0 - p 0 ^ 2 * u 2 * v 2 + p 0 * p 1 * u 0 * v 1
      + p 0 * p 1 * u 1 * v 0 + p 0 * p 2 * u 0 * v 2 + p 0 * p 2 * u 2 * v 0
      + p 1 ^ 2 * u 1 * v 1 - p 1 ^ 2 * u 2 * v 2 + p 1 * p 2 * u 1 * v 2
      + p 1 * p 2 * u 2 * v 1 - u 0 * v 0 - u 1 * v 1) * he
    + (-e 0 * p 0 * u 0 * v 0 + e 0 * p 0 * u 1 * v 1 + e 0 * p 0 * u 2 * v 2
      - e 0 * p 1 * u 0 * v 1 - e 0 * p 1 * u 1 * v 0 - e 0 * p 2 * u 0 * v 2
      - e 0 * p 2 * u 2 * v 0 - e 1 * p 0 * u 0 * v 1 - e 1 * p 0 * u 1 * v 0
      + e 1 * p 1 * u 0 * v 0 - e 1 * p 1 * u 1 * v 1 + e 1 * p 1 * u 2 * v 2
      - e 1 * p 2 * u 1 * v 2 - e 1 * p 2 * u 2 * v 1 - e 2 * p 0 * u 0 * v 2
      - e 2 * p 0 * u 2 * v 0 - e 2 * p 1 * u 1 * v 2 - e 2 * p 1 * u 2 * v 1
      + e 2 * p 2 * u 0 * v 0 + e 2 * p 2 * u 1 * v 1 - e 2 * p 2 * u 2 * v 2) * hpe

/-! ### The corner value `1519/6519`

The azimuthal separation of two cap points is smallest when both sit on the rim. -/

/-- **The azimuth bound, squared.** For `a, b ≥ 59/100` with `ab ≤ 1/2`,
`(1/2 − ab)² ≤ (1519/6519)²(1−a²)(1−b²)`, with equality exactly at `a = b = 59/100`.

Written in the shifted variables `u = a − 59/100`, `v = b − 59/100` the claim is
`584239299·(u+v) ≥ 4019000000 u²v² + 4742420000(u²v+uv²) + 1629750000(u²+v²) + 1346319500uv`,
and the constraint `ab ≤ 1/2` caps `u + v` at `1519/5900`, which is small enough that the
linear term wins. -/
theorem azimuth_sq {a b : ℝ} (ha : 59/100 ≤ a) (hb : 59/100 ≤ b) (hab : a * b ≤ 1/2) :
    (1/2 - a*b)^2 ≤ (1519/6519)^2 * ((1-a^2) * (1-b^2)) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 59/50),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr ha),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr hb),
    sq_nonneg (a*b - 3481/10000)]

/-! ### `2π/5` -/

theorem cos_two_pi_div_five : Real.cos (2*π/5) = (Real.sqrt 5 - 1)/4 := by
  have h : (2*π/5) = 2 * (π/5) := by ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [h5]

/-- `1519/6519 = cos 76.52°` is strictly less than `cos 72°`. This is the whole content of
the count: the azimuthal gaps are genuinely bigger than a fifth of a turn. -/
theorem lt_cos_two_pi_div_five : (1519:ℝ)/6519 < Real.cos (2*π/5) := by
  rw [cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5, Real.sqrt_nonneg 5]

/-- **A gap of at least `76.52°`.** Any `d` in `(0, 2π)` whose cosine is at most `1519/6519`
lies strictly between `2π/5` and `8π/5`. -/
theorem gap_bounds {d : ℝ} (h0 : 0 < d) (h2 : d < 2*π) (hc : Real.cos d ≤ 1519/6519) :
    2*π/5 < d ∧ d < 8*π/5 := by
  have hpi := Real.pi_pos
  have key := lt_cos_two_pi_div_five
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : Real.cos (2*π/5) ≤ Real.cos d :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h
    linarith
  · by_contra h
    push Not at h
    have hle : Real.cos (2*π/5) ≤ Real.cos (2*π - d) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [show (2*π - d) = -(d - 2*π) by ring, Real.cos_neg,
      show d - 2*π = d + (-1 : ℤ) * (2*π) by push_cast; ring, Real.cos_add_int_mul_two_pi] at hle
    linarith

/-- **Five directions do not fit.** A set of five reals, pairwise less than a full turn apart
and pairwise of cosine at most `1519/6519`, cannot exist: the four consecutive gaps already
exceed `8π/5`, but the total span is bounded by `8π/5` for exactly the same reason. -/
theorem no_five {T : Finset ℝ} (hcard : 5 ≤ T.card)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, x - y < 2*π)
    (hcos : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Real.cos (x - y) ≤ 1519/6519) : False := by
  obtain ⟨T', hsub, hc5⟩ := Finset.exists_subset_card_eq hcard
  set g := T'.orderEmbOfFin hc5 with hg
  have hmem : ∀ i, g i ∈ T := fun i => hsub (T'.orderEmbOfFin_mem hc5 i)
  have hlt : ∀ i j : Fin 5, i < j → g i < g j := fun i j h => g.strictMono h
  -- the four consecutive gaps, and the total span
  have gap : ∀ i j : Fin 5, i < j → 2*π/5 < g j - g i := by
    intro i j hij
    refine (gap_bounds (sub_pos.mpr (hlt i j hij)) ?_ ?_).1
    · exact hspan _ (hmem j) _ (hmem i)
    · exact hcos _ (hmem j) _ (hmem i) (hlt i j hij).ne'
  have top : g 4 - g 0 < 8*π/5 := by
    refine (gap_bounds (sub_pos.mpr (hlt 0 4 (by decide))) ?_ ?_).2
    · exact hspan _ (hmem 4) _ (hmem 0)
    · exact hcos _ (hmem 4) _ (hmem 0) (hlt 0 4 (by decide)).ne'
  have g01 := gap 0 1 (by decide)
  have g12 := gap 1 2 (by decide)
  have g23 := gap 2 3 (by decide)
  have g34 := gap 3 4 (by decide)
  linarith

/-! ### Cauchy–Schwarz in three coordinates -/

theorem lagrange3 (u v : Fin 3 → ℝ) :
    dot3 u u * dot3 v v - dot3 u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0)^2 + (u 0 * v 2 - u 2 * v 0)^2 + (u 1 * v 2 - u 2 * v 1)^2 := by
  simp only [dot3]; ring

theorem cauchy3 (u v : Fin 3 → ℝ) : dot3 u v ^ 2 ≤ dot3 u u * dot3 v v := by
  have h := lagrange3 u v
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-! ### The count -/

/-- **Musin's Lemma 2, by direction counting: at most four contacts in the cap.**

If `p` is a unit vector and `S` a set of unit vectors, pairwise at inner product at most `1/2`
(the hard-core separation) and each at inner product at least `59/100` with `p` (inside the
cap), then `S` has at most four elements.

This is sharp: the four upper neighbours of an icosahedral contact configuration realise it,
with margin `1/2 − 1/√5`. -/
theorem cap_card_le_four {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    (hcap : ∀ y ∈ S, 59/100 ≤ dot3 p y) : S.card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  have hcard : 5 ≤ S.card := hcon
  -- notation: the cap coordinate and the projection to `p^⊥`
  set c : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hc
  set z : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => y i - c y * p i with hz
  have hpz : ∀ y, dot3 p (z y) = 0 := by
    intro y; simp only [hz, hc, dot3] at *
    linear_combination (-(p 0 * y 0 + p 1 * y 1 + p 2 * y 2)) * hp
  have hzz : ∀ y ∈ S, dot3 (z y) (z y) = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hunit y hy
    simp only [hz, hc, dot3] at *
    linear_combination h1 + (p 0 * y 0 + p 1 * y 1 + p 2 * y 2)^2 * hp
  have hzz' : ∀ y y', dot3 (z y) (z y') = dot3 y y' - c y * c y' := by
    intro y y'; simp only [hz, hc, dot3] at *
    linear_combination ((p 0 * y 0 + p 1 * y 1 + p 2 * y 2) *
      (p 0 * y' 0 + p 1 * y' 1 + p 2 * y' 2)) * hp
  -- the cap coordinate is strictly less than one
  have hclt : ∀ y ∈ S, c y < 1 := by
    intro y hy
    obtain ⟨y', hy', hne⟩ : ∃ y' ∈ S, y' ≠ y := by
      by_contra h
      push Not at h
      have : S ⊆ {y} := fun w hw => Finset.mem_singleton.mpr (h w hw)
      have := Finset.card_le_card this
      simp at this; omega
    by_contra hge
    push Not at hge
    have hcle : c y ≤ 1 := by nlinarith [cauchy3 p y, hp, hunit y hy]
    have hc1 : c y = 1 := le_antisymm hcle hge
    have hcs := cauchy3 (z y) (z y')
    rw [hzz' y y', hzz y hy, hzz y' hy', hc1] at hcs
    have ht := hsep y hy y' hy' (Ne.symm hne)
    have hc' := hcap y' hy'
    simp only [hc] at hc' hcs ⊢
    nlinarith [hcs, ht, hc']
  -- the frame, built on the projection of one chosen element
  obtain ⟨y₀, hy₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  set R : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (1 - c y ^ 2) with hR
  have hRpos : ∀ y ∈ S, 0 < R y := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sqrt_pos.mpr (by simp only [hc] at *; nlinarith)
  have hRsq : ∀ y ∈ S, R y ^ 2 = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sq_sqrt (by simp only [hc] at *; nlinarith)
  set e : Fin 3 → ℝ := fun i => (R y₀)⁻¹ * z y₀ i with he
  have hee : dot3 e e = 1 := by
    have h := hzz y₀ hy₀
    have hr := hRsq y₀ hy₀
    have hrne : R y₀ ≠ 0 := (hRpos y₀ hy₀).ne'
    have hexp : dot3 e e = (R y₀)⁻¹ ^ 2 * dot3 (z y₀) (z y₀) := by
      simp only [he, dot3]; ring
    rw [hexp, h, ← hr]
    field_simp
  have hpe : dot3 p e = 0 := by
    have hexp : dot3 p e = (R y₀)⁻¹ * dot3 p (z y₀) := by simp only [he, dot3]; ring
    rw [hexp, hpz y₀, mul_zero]
  -- planar coordinates
  set f := cross3 p e with hf
  set A : (Fin 3 → ℝ) → ℝ := fun y => dot3 e (z y) with hA
  set B : (Fin 3 → ℝ) → ℝ := fun y => dot3 f (z y) with hB
  have hpars : ∀ y y', dot3 (z y) (z y') = A y * A y' + B y * B y' := by
    intro y y'
    have := parseval3 p e (z y) (z y') hp hee hpe
    rw [hpz y, hpz y'] at this
    simp only [hA, hB, hf]
    linarith [this]
  have hnormsq : ∀ y ∈ S, A y ^ 2 + B y ^ 2 = R y ^ 2 := by
    intro y hy
    have h := hpars y y
    rw [hzz y hy] at h
    rw [hRsq y hy]; nlinarith [h]
  -- the planar coordinates as a complex number, and its argument
  set w : (Fin 3 → ℝ) → ℂ := fun y => ⟨A y, B y⟩ with hw
  have hNsq : ∀ y, ‖w y‖ ^ 2 = A y ^ 2 + B y ^ 2 := by
    intro y; rw [Complex.sq_norm]; simp only [hw, Complex.normSq_mk]; ring
  have hNR : ∀ y ∈ S, ‖w y‖ = R y := by
    intro y hy
    have h1 : ‖w y‖ ^ 2 = R y ^ 2 := by rw [hNsq y, hnormsq y hy]
    nlinarith [norm_nonneg (w y), h1, (hRpos y hy).le]
  have hwne : ∀ y ∈ S, w y ≠ 0 := by
    intro y hy
    have : 0 < ‖w y‖ := by rw [hNR y hy]; exact hRpos y hy
    exact norm_pos_iff.mp this
  set θ : (Fin 3 → ℝ) → ℝ := fun y => Complex.arg (w y) with hθ
  have hcosdiff : ∀ y ∈ S, ∀ y' ∈ S,
      Real.cos (θ y - θ y') = (A y * A y' + B y * B y') / (R y * R y') := by
    intro y hy y' hy'
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    rw [Real.cos_sub, hθ]
    rw [Complex.cos_arg (hwne y hy), Complex.cos_arg (hwne y' hy'),
      Complex.sin_arg, Complex.sin_arg, hNR y hy, hNR y' hy']
    have hre : (w y).re = A y := rfl
    have him : (w y).im = B y := rfl
    have hre' : (w y').re = A y' := rfl
    have him' : (w y').im = B y' := rfl
    rw [hre, him, hre', him']
    field_simp
  -- the separation, transported to the plane
  have hkey : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → Real.cos (θ y - θ y') ≤ 1519/6519 := by
    intro y hy y' hy' hne
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    have hAB : A y * A y' + B y * B y' = dot3 y y' - c y * c y' := by
      rw [← hpars y y', hzz' y y']
    rw [hcosdiff y hy y' hy', hAB, div_le_iff₀ (by positivity)]
    have ht := hsep y hy y' hy' hne
    rcases le_or_gt (c y * c y') (1/2) with h | h
    · have ha : (59:ℝ)/100 ≤ c y := by simpa [hc] using hcap y hy
      have hb : (59:ℝ)/100 ≤ c y' := by simpa [hc] using hcap y' hy'
      have hsq := azimuth_sq ha hb h
      rw [← hRsq y hy, ← hRsq y' hy'] at hsq
      nlinarith [hsq, mul_pos hy0 hy0', ht]
    · nlinarith [mul_pos hy0 hy0', ht]
  -- distinct points have distinct arguments
  have hinj : Set.InjOn θ ↑S := by
    intro y hy y' hy' heq
    by_contra hne
    have hb := hkey y (by simpa using hy) y' (by simpa using hy') hne
    rw [heq, sub_self, Real.cos_zero] at hb
    norm_num at hb
  -- five arguments on the circle: impossible
  refine no_five (T := S.image θ) ?_ ?_ ?_
  · rw [Finset.card_image_of_injOn hinj]; omega
  · intro x hx y hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have h1 := Complex.arg_le_pi (w a)
    have h2 := Complex.neg_pi_lt_arg (w b)
    simp only [hθ]
    linarith
  · intro x hx y hy hxy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hkey a ha b hb (fun h => hxy (by rw [h]))

/-! ### The cap condition

The inequality that feeds the `h_m` certificates. Musin's is
`2Σcᵢ² − 2S²/(m+1) ≤ 1`, obtained by putting `v* = 2c − (2S/(m+1))·1` into the estimate below;
that needs `v* ≥ 0`, i.e. `(m+1)cᵢ ≥ S`, which bootstraps for `m ≤ 3` but not for `m = 4`.

So the estimate is stated for a general nonnegative weight and used with `vᵢ = cᵢ − 59/100`,
which is nonnegative *by hypothesis*. The resulting condition is weaker but needs no
bootstrapping at all, and it still caps every `h_m`, `m ≤ 4`, below `13`. -/

theorem dot3_sum_right (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 p (fun i => ∑ y ∈ S, f y * y i) = ∑ y ∈ S, f y * dot3 p y := by
  simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem dot3_sum_both (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 (fun i => ∑ y ∈ S, f y * y i) (fun i => ∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * dot3 y y' := by
  have h : ∀ i : Fin 3, (∑ y ∈ S, f y * y i) * (∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * (y i * y' i) := by
    intro i
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  simp only [dot3, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- **The sign-free cap condition.** For unit vectors pairwise at inner product at most `1/2`
and any nonnegative weight `v`,

`2·(Σ vᵧ⟨p,y⟩)² ≤ Σ vᵧ² + (Σ vᵧ)²`.

Cauchy–Schwarz against `p` on the left; on the right the diagonal of the Gram matrix
contributes `Σvᵧ²` and the off-diagonal at most `½((Σv)² − Σv²)`, which is where the
nonnegativity of `v` is used. -/
theorem cap_copositive {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    {v : (Fin 3 → ℝ) → ℝ} (hv : ∀ y ∈ S, 0 ≤ v y) :
    2 * (∑ y ∈ S, v y * dot3 p y) ^ 2 ≤ (∑ y ∈ S, v y ^ 2) + (∑ y ∈ S, v y) ^ 2 := by
  classical
  set w : Fin 3 → ℝ := fun i => ∑ y ∈ S, v y * y i with hw
  have hpw : dot3 p w = ∑ y ∈ S, v y * dot3 p y := dot3_sum_right p S v
  have hww : dot3 w w = ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y' := dot3_sum_both S v
  -- split the double sum into diagonal and off-diagonal
  have hsplit : ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y'
      = (∑ y ∈ S, v y ^ 2) + ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.add_sum_erase S _ hy, hunit y hy]; ring
  have hoff : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y'
      ≤ (1/2) * ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    have hy'S := Finset.mem_of_mem_erase hy'
    have hne : y ≠ y' := (Finset.ne_of_mem_erase hy').symm
    have := hsep y hy y' hy'S hne
    have hvv : 0 ≤ v y * v y' := mul_nonneg (hv y hy) (hv y' hy'S)
    nlinarith [this, hvv]
  have hcross : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y'
      = (∑ y ∈ S, v y) ^ 2 - ∑ y ∈ S, v y ^ 2 := by
    have : ∀ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' = v y * (∑ y' ∈ S, v y') - v y ^ 2 := by
      intro y hy
      rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun y' => v y * v y') hy]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hcs := cauchy3 p w
  rw [hp, one_mul, hpw, hww, hsplit] at hcs
  rw [hcross] at hoff
  linarith [hcs, hoff]

/-! ### A tight majorant -/

/-- A **tight** degree-5 majorant of `c ↦ f(-c)` on `[59/100, 1]`.

`musinMaj`, built for `h₂`, sits a uniform `0.020`–`0.024` above `f(-c)`; summed over four cap
points that eats `0.08` of the `0.13` budget in `h₄`.  This one is the Chebyshev-optimal
degree-5 majorant, bumped by `1/500` so that the gap stays bounded away from zero (an
equioscillating majorant touches `f`, which would make the certificate below singular).  Its
gap is under `0.0064`, leaving margin `0.11` at `m = 4` instead of `0.034`. -/
noncomputable def musinMaj2 (c : ℝ) : ℝ := (131550023/1000000) + (-472486271/500000) * c ^ 1 + (2712544477/1000000) * c ^ 2 + (-970588931/250000) * c ^ 3 + (2760056463/1000000) * c ^ 4 + (-774046303/1000000) * c ^ 5

/-- `f(-c) ≤ musinMaj2 c` on the cap. Markov–Lukács again:
`400·(musinMaj2 c - f(-c)) = (c - 59/100)·s₁ + (1 - c)·s₂` with `s₁, s₂` sums of squares. -/
theorem musinF_le_maj2 {c : ℝ} (h1 : 59/100 ≤ c) (h2 : c ≤ 1) : musinF (-c) ≤ musinMaj2 c := by
  have h3 : (0:ℝ) ≤ c - 59/100 := by linarith
  have h4 : (0:ℝ) ≤ 1 - c := by linarith
  have hs1 : (0:ℝ) ≤ (480014358763/5125000) * ((1) + (-1455051441919/480014358763) * c ^ 1 + (2725627981045/1920057435052) * c ^ 2 + (9985669796793/3840114870104) * c ^ 3 + (-1916152357391/960028717526) * c ^ 4) ^ 2 + (104720027416570650554787/1968058870928300000) * ((1) * c ^ 1 + (-1795800790000612668254549/523600137082853252773935) * c ^ 2 + (2035883017602186091566428/523600137082853252773935) * c ^ 3 + (-1527518233147633994889557/1047200274165706505547870) * c ^ 4) ^ 2 + (977627295766378029788258136702947/42935211240793966727462670000000) * ((1) * c ^ 2 + (-3000974023241033924639861804296333/1955254591532756059576516273405894) * c ^ 3 + (661511957361585580713208122172648/977627295766378029788258136702947) * c ^ 4) ^ 2 + (29844169626897792998706635960053625952293/20041359563210749610659291802410413500000) * ((1) * c ^ 3 + (-7438092614390229999702164441752499813913/17053811215370167427832363405744929115596) * c ^ 4) ^ 2 + (13302616575670502662349023635703062964479501917/39954643418867249402350108550602405356539200000) * ((1) * c ^ 4) ^ 2 := by positivity
  have hs2 : (0:ℝ) ≤ (55289626882017/512500000) * ((1) + (-358106750250725/110579253764034) * c ^ 1 + (22851594748475/10052659433094) * c ^ 2 + (87632742822275/55289626882017) * c ^ 3 + (-181412950004675/110579253764034) * c ^ 4) ^ 2 + (51523924836017753402487071/1770995861064607031250) * ((1) * c ^ 1 + (-13722171506763566676453049525/3297531189505136217759172544) * c ^ 2 + (9328184308562922501663970825/1648765594752568108879586272) * c ^ 3 + (-8288448819289077375480699475/3297531189505136217759172544) * c ^ 4) ^ 2 + (249316291734781414435999946896236867751/6759938938485529246406303715200000000) * ((1) * c ^ 2 + (-426577345828752970701134320902535004550/249316291734781414435999946896236867751) * c ^ 3 + (208105141216637563331660473068110885425/249316291734781414435999946896236867751) * c ^ 4) ^ 2 + (1029955008080908211808251200206073258155809273187/511098398056301899593799891137285578889550000000) * ((1) * c ^ 3 + (-177465094974133496235539356557387301300314651550/343318336026969403936083733402024419385269757729) * c ^ 4) ^ 2 + (199311715477595857321615892474755335088514729429438199/563042071084229822455177322779320047791842402675560000) * ((1) * c ^ 4) ^ 2 := by positivity
  rw [musinF, musinMaj2, div_le_iff₀ (by norm_num : (0:ℝ) < 400)]
  nlinarith [mul_nonneg h3 hs1, mul_nonneg h4 hs2]

#check musinF_le_maj2

private theorem musin_maj_bound_four {c₁ c₂ c₃ c₄ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1) (ha2 : 59/100 ≤ c₂) (hb2 : c₂ ≤ 1) (ha3 : 59/100 ≤ c₃) (hb3 : c₃ ≤ 1) (ha4 : 59/100 ≤ c₄) (hb4 : c₄ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃ + (c₄ - 59/100) * c₄) ^ 2 ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2 + (c₄ - 59/100) ^ 2) + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100) + (c₄ - 59/100)) ^ 2) :
    0 ≤ (2889 / 1000 : ℝ) - (musinMaj2 c₁ + musinMaj2 c₂ + musinMaj2 c₃ + musinMaj2 c₄) := by
  obtain ⟨x₁, rfl⟩ : ∃ x : ℝ, c₁ = (41 * x + 59) / 100 := ⟨(100 * c₁ - 59) / 41, by ring⟩
  obtain ⟨x₂, rfl⟩ : ∃ x : ℝ, c₂ = (41 * x + 59) / 100 := ⟨(100 * c₂ - 59) / 41, by ring⟩
  obtain ⟨x₃, rfl⟩ : ∃ x : ℝ, c₃ = (41 * x + 59) / 100 := ⟨(100 * c₃ - 59) / 41, by ring⟩
  obtain ⟨x₄, rfl⟩ : ∃ x : ℝ, c₄ = (41 * x + 59) / 100 := ⟨(100 * c₄ - 59) / 41, by ring⟩
  have g0 : (0:ℝ) ≤ x₁ := by linarith
  have G0 : x₁ ≤ 1 := by linarith
  have g1 : (0:ℝ) ≤ x₂ := by linarith
  have G1 : x₂ ≤ 1 := by linarith
  have g2 : (0:ℝ) ≤ x₃ := by linarith
  have G2 : x₃ ≤ 1 := by linarith
  have g3 : (0:ℝ) ≤ x₄ := by linarith
  have G3 : x₄ ≤ 1 := by linarith
  let total := x₁ + x₂ + x₃ + x₄
  let squares := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2
  have hG : 0 ≤ squares + total ^ 2 - 2 * (59 / 100 * total + 41 / 100 * squares) ^ 2 := by
    dsimp only [total, squares]
    nlinarith only [hq]
  have hMul : 0 ≤ (5 / 2 + 17 / 100 * total) *
      (squares + total ^ 2 - 2 * (59 / 100 * total + 41 / 100 * squares) ^ 2) := by
    refine mul_nonneg ?_ hG
    dsimp only [total]
    positivity
  have hR := SimplexCertificate.residual_of_box musinMaj2
    (by intro c; simp [musinMaj2, SimplexCertificate.majorHomogeneous])
    [x₁, x₂, x₃, x₄] rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx;
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx;
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  simp only [SimplexCertificate.residual, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hR
  have hR' : 0 ≤ (2889 / 1000 : ℝ) -
      (musinMaj2 ((41 * x₁ + 59) / 100) + musinMaj2 ((41 * x₂ + 59) / 100) +
        musinMaj2 ((41 * x₃ + 59) / 100) + musinMaj2 ((41 * x₄ + 59) / 100)) -
      (5 / 2 + 17 / 100 * total) *
        (squares + total ^ 2 - 2 * (59 / 100 * total + 41 / 100 * squares) ^ 2) := by
    simpa only [total, squares, add_assoc] using hR
  have hF := le_trans hMul (sub_nonneg.mp hR')
  exact hF

theorem musin_h_1 {c₁ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁) ^ 2 ≤ ((c₁ - 59/100) ^ 2) + ((c₁ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) < 13 := by
  have hmajor := musin_maj_bound_four (c₂ := 59 / 100) (c₃ := 59 / 100) (c₄ := 59 / 100) ha1 hb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hq)
  have hp : 0 ≤ musinMaj2 (59 / 100) := by norm_num [musinMaj2]
  have m1 := musinF_le_maj2 ha1 hb1
  linarith only [hmajor, musinF_one, m1, hp]

theorem musin_h_2 {c₁ c₂ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1) (ha2 : 59/100 ≤ c₂) (hb2 : c₂ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂) ^ 2 ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2) + ((c₁ - 59/100) + (c₂ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) + musinF (-c₂) < 13 := by
  have hmajor := musin_maj_bound_four (c₃ := 59 / 100) (c₄ := 59 / 100) ha1 hb1 ha2 hb2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hq)
  have hp : 0 ≤ musinMaj2 (59 / 100) := by norm_num [musinMaj2]
  have m1 := musinF_le_maj2 ha1 hb1
  have m2 := musinF_le_maj2 ha2 hb2
  linarith only [hmajor, musinF_one, m1, m2, hp]

theorem musin_h_3 {c₁ c₂ c₃ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1) (ha2 : 59/100 ≤ c₂) (hb2 : c₂ ≤ 1) (ha3 : 59/100 ≤ c₃) (hb3 : c₃ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃) ^ 2 ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2) + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) < 13 := by
  have hmajor := musin_maj_bound_four (c₄ := 59 / 100) ha1 hb1 ha2 hb2 ha3 hb3 (by norm_num) (by norm_num)
    (by simpa using hq)
  have hp : 0 ≤ musinMaj2 (59 / 100) := by norm_num [musinMaj2]
  have m1 := musinF_le_maj2 ha1 hb1
  have m2 := musinF_le_maj2 ha2 hb2
  have m3 := musinF_le_maj2 ha3 hb3
  linarith only [hmajor, musinF_one, m1, m2, m3, hp]

theorem musin_h_4 {c₁ c₂ c₃ c₄ : ℝ} (ha1 : 59/100 ≤ c₁) (hb1 : c₁ ≤ 1) (ha2 : 59/100 ≤ c₂) (hb2 : c₂ ≤ 1) (ha3 : 59/100 ≤ c₃) (hb3 : c₃ ≤ 1) (ha4 : 59/100 ≤ c₄) (hb4 : c₄ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃ + (c₄ - 59/100) * c₄) ^ 2 ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2 + (c₄ - 59/100) ^ 2) + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100) + (c₄ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) + musinF (-c₄) < 13 := by
  have hmajor := musin_maj_bound_four ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 hq
  have m1 := musinF_le_maj2 ha1 hb1
  have m2 := musinF_le_maj2 ha2 hb2
  have m3 := musinF_le_maj2 ha3 hb3
  have m4 := musinF_le_maj2 ha4 hb4
  linarith only [hmajor, musinF_one, m1, m2, m3, m4]

/-- The `m = 3` case of Musin's Lemma 3. -/
def MusinH3 : Prop := ∀ c₁ c₂ c₃ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) < 13

/-- The `m = 4` case of Musin's Lemma 3. -/
def MusinH4 : Prop := ∀ c₁ c₂ c₃ c₄ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 → 59/100 ≤ c₄ → c₄ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃ + (c₄ - 59/100) * c₄) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2 + (c₄ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100) + (c₄ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) + musinF (-c₄) < 13

/-! ### The assembly

`musin_lemma2` gives `N² ≤ ΣΣ f`. Musin's Lemma 3 gives the matching upper bound `ΣΣ f < 13N`,
one row at a time: the diagonal contributes `f(1)`, everything outside the cap contributes at
most `0` by `musin_f_nonpos`, and the cap contains at most four points by `cap_card_le_four`,
each of which is covered by one of `musin_h_0` … `musin_h_4`. Together `N < 13`. -/

/-- The four cap cases, indexed by a finite set instead of by arity. -/
theorem musin_cap_sum (H3 : MusinH3) (H4 : MusinH4)
    {C : Finset (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → ℝ} (hcard : C.card ≤ 4)
    (ha : ∀ y ∈ C, 59/100 ≤ g y) (hb : ∀ y ∈ C, g y ≤ 1)
    (hq : 2 * (∑ y ∈ C, (g y - 59/100) * g y) ^ 2
          ≤ (∑ y ∈ C, (g y - 59/100) ^ 2) + (∑ y ∈ C, (g y - 59/100)) ^ 2) :
    musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 := by
  interval_cases h : C.card
  · rw [Finset.card_eq_zero.mp h]; simpa using musin_h_zero
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at hq ⊢
    exact musin_h_1 (ha a (by simp)) (hb a (by simp)) (by linarith)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    simp only [Finset.sum_pair hab] at hq ⊢
    have e := musin_h_2 (ha a (by simp)) (hb a (by simp)) (ha b (by simp)) (hb b (by simp))
      (by linarith)
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
    simp only [hs] at hq ⊢
    have e := H3 (g a) (g b) (g c) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (by linarith)
    linarith
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c, d} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c + f d := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
    simp only [hs] at hq ⊢
    have e := H4 (g a) (g b) (g c) (g d) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (ha d (by simp)) (hb d (by simp))
      (by linarith)
    linarith

/-- **Musin's Lemma 3**: every row of `f(⟨u,v⟩)` sums to less than `13`.

The diagonal contributes `f(1) = 10.11`. Everything at inner product in `[−59/100, 1/2]`
contributes at most `0`. What is left is the cap around `−u`, which holds at most four points
by `cap_card_le_four`, and those are exactly the `h_m` cases. -/
theorem musin_row (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) {u : Fin 3 → ℝ} (hu : u ∈ S) :
    ∑ v ∈ S, musinF (dot3 u v) < 13 := by
  classical
  set p : Fin 3 → ℝ := fun i => -u i with hp
  set g : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hg
  have hpy : ∀ y, g y = -dot3 u y := fun y => by simp only [hg, hp, dot3]; ring
  have hpp : dot3 p p = 1 := by
    have := hunit u hu; simp only [hp, dot3] at *; linarith
  set C : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => 59/100 ≤ g y) with hC
  set R : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => ¬ (59/100 ≤ g y)) with hR
  have hsplit : ∑ v ∈ S, musinF (dot3 u v)
      = musinF 1 + ((∑ y ∈ C, musinF (dot3 u y)) + ∑ y ∈ R, musinF (dot3 u y)) := by
    rw [← Finset.add_sum_erase S _ hu, hunit u hu, hC, hR]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (S.erase u) _ _).symm
  have hrest : ∑ y ∈ R, musinF (dot3 u y) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy => ?_
    rw [hR, Finset.mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 : -59/100 ≤ dot3 u y := by rw [hpy] at hy2; push Not at hy2; linarith
    exact musin_f_nonpos h1
      (hcode u hu y (Finset.mem_of_mem_erase hy1) (Finset.ne_of_mem_erase hy1).symm)
  have hCsub : ∀ y ∈ C, y ∈ S := fun y hy =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
  have hCa : ∀ y ∈ C, 59/100 ≤ g y := fun y hy => (Finset.mem_filter.mp hy).2
  have hCb : ∀ y ∈ C, g y ≤ 1 := fun y hy => by
    have hu1 := hunit y (hCsub y hy)
    nlinarith [cauchy3 p y, hpp, hu1]
  have hcard : C.card ≤ 4 :=
    cap_card_le_four hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne) hCa
  have hq := cap_copositive (S := C) hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne)
      (v := fun y => g y - 59/100) (fun y hy => by linarith [hCa y hy])
  have hcap : musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 :=
    musin_cap_sum H3 H4 hcard hCa hCb hq
  have hrw : ∑ y ∈ C, musinF (dot3 u y) = ∑ y ∈ C, musinF (-(g y)) :=
    Finset.sum_congr rfl fun y _ => by rw [hpy, neg_neg]
  rw [hsplit, hrw]
  linarith

/-- **The kissing number of `S²` is at most twelve** — the Newton–Gregory question, settled.

`musin_lemma2` gives `N² ≤ ΣΣ f` from the degree-9 positive-definite kernel; `musin_row` gives
`ΣΣ f < 13N`. Hence `N < 13`. -/
theorem card_le_twelve (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) : S.card ≤ 12 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlo := musin_lemma2 hunit
  have hhi : ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < 13 * (S.card : ℝ) := by
    calc ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < ∑ _u ∈ S, (13 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun u hu => musin_row H3 H4 hunit hcode hu
      _ = 13 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hlt : (S.card : ℝ) < 13 := by nlinarith [hlo, hhi]
  have : S.card < 13 := by exact_mod_cast hlt
  omega

/-! ### The last two cases, certified

Same shape as `h₁` and `h₂`: one polynomial inequality each, under the same sign-free cap
condition, with a rounded-Cholesky-plus-diagonally-dominant-remainder certificate. -/

#check card_le_twelve

/-- `h₃ < 13`: three points in the cap. -/
theorem musinH3_holds : MusinH3 :=
  fun _ _ _ a1 b1 a2 b2 a3 b3 hq => musin_h_3 a1 b1 a2 b2 a3 b3 hq

theorem musinH4_holds : MusinH4 :=
  fun _ _ _ _ a1 b1 a2 b2 a3 b3 a4 b4 hq => musin_h_4 a1 b1 a2 b2 a3 b3 a4 b4 hq

/-! ### Unconditional statements -/

/-- **The kissing number of three-space is twelve.** -/
theorem card_le_twelve' {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) : S.card ≤ 12 :=
  card_le_twelve musinH3_holds musinH4_holds hunit hcode


/-! ### Back to the sphere -/

/-- **At most twelve unit vectors on `S²` are pairwise at distance one.** -/
theorem kissing_le_twelve (H3 : MusinH3) (H4 : MusinH4) (S : Finset E3)
    (hunit : ∀ u ∈ S, ‖u‖ = 1) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) :
    S.card ≤ 12 := by
  classical
  have hinj : Set.InjOn (fun u : E3 => WithLp.ofLp u) ↑S :=
    fun a _ b _ h => WithLp.ofLp_injective _ h
  rw [← Finset.card_image_of_injOn hinj]
  set T : Finset (Fin 3 → ℝ) := S.image (fun u : E3 => WithLp.ofLp u) with hT
  have hmem : ∀ x ∈ T, ∃ w ∈ S, WithLp.ofLp w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw, rfl⟩
  refine card_le_twelve H3 H4 (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    exact dot3_self_of_norm (hunit w hw)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    obtain ⟨w', hw', rfl⟩ := hmem y hy
    exact dot3_le_half (hunit w hw) (hunit w' hw')
      (hsep w hw w' hw' fun h => hxy (by rw [h]))

/-- **`KissingBound3`**, the hypothesis the whole 3D file was written against, discharged down
to the two remaining polynomial inequalities. -/
theorem kissingBound3_of (H3 : MusinH3) (H4 : MusinH4) : KissingBound3 :=
  fun S h1 h2 => kissing_le_twelve H3 H4 S h1 h2

/-- **`E ≥ −6N`** for a hard-core configuration in `ℝ³`, modulo `h₃` and `h₄`. This is the 3D
bulk bound: the exact analogue of `E ≥ −3N` in the plane. -/
theorem energy_ge_six (H3 : MusinH3) (H4 : MusinH4) {X : Finset E3} (hX : HardCore X) :
    -6 * (X.card : ℝ) ≤ energy X :=
  energy_ge_twelve (kissingBound3_of H3 H4) hX

/-! ### Unconditional forms of the sphere statements -/

/-- **`KissingBound3`**, unconditionally. -/
theorem kissingBound3 : KissingBound3 := kissingBound3_of musinH3_holds musinH4_holds

/-- **`E ≥ −6N`** for a hard-core configuration in `ℝ³`, unconditionally. -/
theorem energy_ge_six' {X : Finset E3} (hX : HardCore X) :
    -6 * (X.card : ℝ) ≤ energy X :=
  energy_ge_six musinH3_holds musinH4_holds hX

end Kissing3D

end

section

/-!
# Twelve unit vectors at mutual distance at least one

The vertices of the cuboctahedron, `(±1, ±1, 0)/√2` and permutations, are twelve unit vectors
whose pairwise distances are at least `1`. So the bound of `KissingNumber.Musin` is attained.

The points are the images of twelve integer vectors `w` with `|w|² = 2` under `w ↦ w / √2`.
Both the unit norms and the separations reduce to integer facts about the `w`, which are
checked by `decide`.
-/

namespace Kissing3D

open Finset

/-- The twelve integer vectors with two coordinates `±1` and one `0`. -/
def cuboW : Finset (Fin 3 → ℤ) :=
  {![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0],
   ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
   ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]}

/-- `w ↦ w / √2`. -/
noncomputable def cuboEmb (w : Fin 3 → ℤ) : E3 :=
  WithLp.toLp 2 (fun i => (w i : ℝ) / Real.sqrt 2)

/-- The cuboctahedron: twelve unit vectors. -/
noncomputable def cubo : Finset E3 := cuboW.image cuboEmb

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity

lemma cuboEmb_norm_sq (w : Fin 3 → ℤ) :
    ‖cuboEmb w‖ ^ 2 = ((∑ i, w i ^ 2 : ℤ) : ℝ) / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [cuboEmb, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  push_cast
  field_simp
  rw [sqrt2_sq]
  ring

lemma cuboEmb_dist_sq (w w' : Fin 3 → ℤ) :
    dist (cuboEmb w) (cuboEmb w') ^ 2 = ((∑ i, (w i - w' i) ^ 2 : ℤ) : ℝ) / 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [cuboEmb, Real.dist_eq, sq_abs, Fin.sum_univ_three]
  push_cast
  field_simp
  rw [sqrt2_sq]
  ring

private lemma cuboW_norm : ∀ w ∈ cuboW, ∑ i, w i ^ 2 = 2 := by decide

private lemma cuboW_sep : ∀ w ∈ cuboW, ∀ w' ∈ cuboW, w ≠ w' → 2 ≤ ∑ i, (w i - w' i) ^ 2 := by
  decide

lemma cuboEmb_injective : Function.Injective cuboEmb := by
  intro w w' h
  funext i
  have := congrArg (fun x : E3 => x i) h
  simp only [cuboEmb] at this
  have h2 := (div_left_inj' sqrt2_ne).mp this
  exact_mod_cast h2

theorem card_cubo : cubo.card = 12 := by
  rw [cubo, card_image_of_injective _ cuboEmb_injective]
  decide

theorem cubo_unit : ∀ u ∈ cubo, ‖u‖ = 1 := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
  have h := cuboEmb_norm_sq w
  rw [cuboW_norm w hw] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (cuboEmb w)]

theorem cubo_sep : ∀ u ∈ cubo, ∀ v ∈ cubo, u ≠ v → 1 ≤ dist u v := by
  intro u hu v hv huv
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
  obtain ⟨w', hw', rfl⟩ := mem_image.mp hv
  have hne : w ≠ w' := fun h => huv (h ▸ rfl)
  have h := cuboEmb_dist_sq w w'
  have h2 : (2 : ℝ) ≤ ((∑ i, (w i - w' i) ^ 2 : ℤ) : ℝ) := by exact_mod_cast cuboW_sep w hw w' hw' hne
  have h0 := dist_nonneg (x := cuboEmb w) (y := cuboEmb w')
  nlinarith [h, h2]

end Kissing3D

end

open scoped InnerProductSpace

private theorem kissing_separation_iff {x y : KissingNumber.Ambient 3}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ ≤ (1 : ℝ) / 2 ↔ 1 ≤ dist x y := by
  rw [dist_eq_norm]
  have hs := norm_sub_sq_real x y
  rw [hx, hy] at hs
  have hn := norm_nonneg (x - y)
  constructor
  · intro h
    by_contra! hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hl.le)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hn]

theorem solution : KissingNumber.kissingNumber 3 = (12 : ℕ∞) := by
  unfold KissingNumber.kissingNumber
  apply le_antisymm
  · apply iSup_le
    intro C
    exact ENat.natCast_le_natCast.mpr
      (Kissing3D.kissingBound3 C.points C.unit_norm
        (fun x hx y hy hxy =>
          (kissing_separation_iff (C.unit_norm x hx) (C.unit_norm y hy)).mp
            (C.inner_le x hx y hy hxy)))
  · let C : KissingNumber.KissingConfig 3 :=
      { points := Kissing3D.cubo
        unit_norm := Kissing3D.cubo_unit
        inner_le := fun x hx y hy hxy =>
          (kissing_separation_iff (Kissing3D.cubo_unit x hx) (Kissing3D.cubo_unit y hy)).mpr
            (Kissing3D.cubo_sep x hx y hy hxy) }
    have hc : C.points.card = 12 := Kissing3D.card_cubo
    calc
      (12 : ℕ∞) = (C.points.card : ℕ∞) := by norm_num [hc]
      _ ≤ ⨆ D : KissingNumber.KissingConfig 3, (D.points.card : ℕ∞) :=
        le_iSup (fun D : KissingNumber.KissingConfig 3 => (D.points.card : ℕ∞)) C

#check solution
#print axioms solution
